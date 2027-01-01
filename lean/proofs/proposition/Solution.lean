import Target
open PowerSeries Finset

lemma geom_mul (s : ℤ) (k : ℕ) (hk : 0 < k) : tripodGeometric s k * (1 - C s * X ^ k) = 1 := by
  ext t
  rw [mul_sub, mul_one, map_sub]
  simp only [tripodGeometric, coeff_mk]
  have hmul : coeff t (mk (fun t => if k ∣ t then s ^ (t / k) else 0) * (C s * X ^ k))
      = if k ≤ t then (if k ∣ (t - k) then s ^ ((t - k) / k) else 0) * s else 0 := by
    rw [mul_comm (C s) (X ^ k), ← mul_assoc, coeff_mul_C, coeff_mul_X_pow']
    by_cases h : k ≤ t
    · rw [ite_eq_left h, coeff_mk, ite_eq_left h]
    · rw [ite_eq_right h, zero_mul, ite_eq_right h]
  rw [hmul]
  by_cases ht : t = 0
  · subst ht
    rw [coeff_one, ite_eq_left rfl, ite_eq_left (dvd_zero k), Nat.zero_div, pow_zero,
      ite_eq_right (by omega), sub_zero]
  · rw [coeff_one, ite_eq_right ht]
    by_cases hkt : k ∣ t
    · rw [ite_eq_left hkt]
      have hle : k ≤ t := Nat.le_of_dvd (Nat.pos_of_ne_zero ht) hkt
      rw [ite_eq_left hle]
      have hdvd : k ∣ (t - k) := Nat.dvd_sub hkt dvd_rfl
      rw [ite_eq_left hdvd]
      obtain ⟨q, hq⟩ := hkt
      have hq1 : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with h | h
        · subst h; simp at hq; omega
        · exact h
      have e1 : t / k = q := by rw [hq, Nat.mul_div_cancel_left _ hk]
      have e2 : (t - k) / k = q - 1 := by
        rw [hq, show k * q - k = k * (q - 1) by rw [Nat.mul_sub, mul_one]]
        rw [Nat.mul_div_cancel_left _ hk]
      rw [e1, e2, ← pow_succ, Nat.sub_add_cancel hq1, sub_self]
    · rw [ite_eq_right hkt]
      by_cases hle : k ≤ t
      · rw [ite_eq_left hle]
        have : ¬ k ∣ (t - k) := by
          intro h
          apply hkt
          have := Nat.dvd_add h (dvd_refl k)
          rwa [Nat.sub_add_cancel hle] at this
        rw [ite_eq_right this, zero_mul, sub_zero]
      · rw [ite_eq_right hle, sub_zero]

lemma geom_one (k : ℕ) (hk : 0 < k) : tripodGeometric 1 k * (1 - X ^ k) = 1 := by
  have := geom_mul 1 k hk
  simpa using this

lemma geom_neg (k : ℕ) (hk : 0 < k) : tripodGeometric (-1) k * (1 + X ^ k) = 1 := by
  have := geom_mul (-1) k hk
  simpa [sub_neg_eq_add] using this

lemma geom_pair (k : ℕ) (hk : 0 < k) : tripodGeometric 1 k * tripodGeometric (-1) k = tripodGeometric 1 (2 * k) := by
  have h1 := geom_one k hk
  have h2 := geom_neg k hk
  have h3 := geom_one (2 * k) (by omega)
  have hfac : ((1 : PowerSeries ℤ) - X ^ k) * (1 + X ^ k) = 1 - X ^ (2 * k) := by
    rw [two_mul, pow_add]; ring
  have key : tripodGeometric 1 k * tripodGeometric (-1) k * (1 - X ^ (2 * k)) = 1 := by
    rw [← hfac]
    calc tripodGeometric 1 k * tripodGeometric (-1) k * ((1 - X ^ k) * (1 + X ^ k))
        = (tripodGeometric 1 k * (1 - X ^ k)) * (tripodGeometric (-1) k * (1 + X ^ k)) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  calc tripodGeometric 1 k * tripodGeometric (-1) k
      = tripodGeometric 1 k * tripodGeometric (-1) k * (tripodGeometric 1 (2 * k) * (1 - X ^ (2 * k))) := by
        rw [h3, mul_one]
    _ = (tripodGeometric 1 k * tripodGeometric (-1) k * (1 - X ^ (2 * k))) * tripodGeometric 1 (2 * k) := by ring
    _ = tripodGeometric 1 (2 * k) := by rw [key, one_mul]



def Agree (D : ℕ) (f g : PowerSeries ℤ) : Prop := ∀ t ≤ D, coeff t f = coeff t g

lemma Agree.refl (D : ℕ) (f : PowerSeries ℤ) : Agree D f f := fun _ _ => rfl
lemma Agree.symm {D : ℕ} {f g : PowerSeries ℤ} (h : Agree D f g) : Agree D g f := fun t ht => (h t ht).symm
lemma Agree.trans {D : ℕ} {f g h : PowerSeries ℤ} (h1 : Agree D f g) (h2 : Agree D g h) : Agree D f h :=
  fun t ht => (h1 t ht).trans (h2 t ht)

lemma Agree.mul_right {D : ℕ} {f g : PowerSeries ℤ} (h : Agree D f g) (k : PowerSeries ℤ) :
    Agree D (f * k) (g * k) := by
  intro t ht
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p.1 + p.2 = t := Finset.mem_antidiagonal.mp hp
  rw [h p.1 (by omega)]

lemma Agree.mul_left {D : ℕ} {f g : PowerSeries ℤ} (h : Agree D f g) (k : PowerSeries ℤ) :
    Agree D (k * f) (k * g) := by
  rw [mul_comm k f, mul_comm k g]; exact h.mul_right k

lemma Agree.mul {D : ℕ} {f g f' g' : PowerSeries ℤ} (h : Agree D f g) (h' : Agree D f' g') :
    Agree D (f * f') (g * g') :=
  (h.mul_right f').trans (h'.mul_left g)

lemma Agree.sum {D : ℕ} {ι : Type*} (s : Finset ι) {f g : ι → PowerSeries ℤ}
    (h : ∀ i ∈ s, Agree D (f i) (g i)) : Agree D (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro t ht
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi t ht

lemma Agree.prod {D : ℕ} {ι : Type*} (s : Finset ι) {f g : ι → PowerSeries ℤ}
    (h : ∀ i ∈ s, Agree D (f i) (g i)) : Agree D (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Agree.refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma Agree.mono {D D' : ℕ} {f g : PowerSeries ℤ} (h : Agree D' f g) (hD : D ≤ D') : Agree D f g :=
  fun t ht => h t (le_trans ht hD)

lemma geom_high (s : ℤ) (k D : ℕ) (hk : D < k) : Agree D (tripodGeometric s k) 1 := by
  intro t ht
  simp only [tripodGeometric, coeff_mk]
  by_cases ht0 : t = 0
  · subst ht0
    rw [ite_eq_left (dvd_zero k), Nat.zero_div, pow_zero, coeff_one, ite_eq_left rfl]
  · have hnd : ¬ k ∣ t := by
      intro hd
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hd
      omega
    rw [ite_eq_right hnd, coeff_one, ite_eq_right ht0]

lemma pow_high (k D : ℕ) (hk : D < k) : Agree D ((X : PowerSeries ℤ) ^ k) 0 := by
  intro t ht
  rw [coeff_X_pow, ite_eq_right (by omega), map_zero]

noncomputable def PP (k : ℕ) : PowerSeries ℤ := ∏ j ∈ range k, tripodGeometric 1 (j + 1)
noncomputable def PN (k : ℕ) : PowerSeries ℤ := ∏ j ∈ range k, tripodGeometric (-1) (j + 1)
noncomputable def QQ (k : ℕ) : PowerSeries ℤ := ∏ j ∈ range k, (1 - (X : PowerSeries ℤ) ^ (j + 1))
noncomputable def QN (k : ℕ) : PowerSeries ℤ := ∏ j ∈ range k, (1 + (X : PowerSeries ℤ) ^ (j + 1))
noncomputable def TN (r L : ℕ) : PowerSeries ℤ := ∏ j ∈ range L, tripodGeometric (-1) (r + j)
noncomputable def TP (r L : ℕ) : PowerSeries ℤ := ∏ j ∈ range L, tripodGeometric 1 (r + j)
noncomputable def UN (r L : ℕ) : PowerSeries ℤ := ∏ j ∈ range L, (1 + (X : PowerSeries ℤ) ^ (r + j))

lemma PP_mul_QQ (k : ℕ) : PP k * QQ k = 1 := by
  unfold PP QQ
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  exact geom_one (j + 1) (by omega)

lemma PN_mul_QN (k : ℕ) : PN k * QN k = 1 := by
  unfold PN QN
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  exact geom_neg (j + 1) (by omega)

lemma TN_mul_UN (r L : ℕ) (hr : 0 < r) : TN r L * UN r L = 1 := by
  unfold TN UN
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  exact geom_neg (r + j) (by omega)

lemma prod_range_add' {M : Type*} [CommMonoid M] (f : ℕ → M) (a b : ℕ) :
    ∏ j ∈ range (a + b), f j = (∏ j ∈ range a, f j) * ∏ j ∈ range b, f (a + j) := by
  rw [Finset.prod_range_add]

lemma QN_add (a b : ℕ) : QN (a + b) = QN a * ∏ j ∈ range b, (1 + (X : PowerSeries ℤ) ^ (a + 1 + j)) := by
  unfold QN
  rw [prod_range_add']
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 2
  omega

lemma PP_add (a b : ℕ) : PP (a + b) = PP a * ∏ j ∈ range b, tripodGeometric 1 (a + 1 + j) := by
  unfold PP
  rw [prod_range_add']
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  omega

lemma PN_add (a b : ℕ) : PN (a + b) = PN a * ∏ j ∈ range b, tripodGeometric (-1) (a + 1 + j) := by
  unfold PN
  rw [prod_range_add']
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  omega

noncomputable def BB (m n : ℕ) : PowerSeries ℤ := ∏ i ∈ range n, (1 + (X : PowerSeries ℤ) ^ (m + 1 + i))
noncomputable def UU (m n : ℕ) : PowerSeries ℤ := X ^ n * PP n * BB m n
noncomputable def PS (m M : ℕ) : PowerSeries ℤ := ∑ n ∈ range (M + 1), UU m n
noncomputable def RR (m M : ℕ) : PowerSeries ℤ := (∏ j ∈ range M, (1 + (X : PowerSeries ℤ) ^ (m + 2 + j))) * PP M

lemma PP_succ (k : ℕ) : PP (k + 1) = PP k * tripodGeometric 1 (k + 1) := by
  unfold PP; rw [Finset.prod_range_succ]
lemma BB_succ (m n : ℕ) : BB m (n + 1) = BB m n * (1 + X ^ (m + 1 + n)) := by
  unfold BB; rw [Finset.prod_range_succ]
lemma QQ_succ (k : ℕ) : QQ (k + 1) = QQ k * (1 - X ^ (k + 1)) := by
  unfold QQ; rw [Finset.prod_range_succ]

lemma qbinom_fin (m M : ℕ) : PS m M = RR m M := by
  induction M with
  | zero =>
    simp [PS, RR, UU, PP, BB]
  | succ M ih =>
    have hP : PP (M + 1) * (1 - X ^ (M + 1)) = PP M := by
      calc PP (M + 1) * (1 - X ^ (M + 1)) = PP M * (tripodGeometric 1 (M + 1) * (1 - X ^ (M + 1))) := by
            rw [PP_succ]; ring
        _ = PP M := by rw [geom_one (M + 1) (by omega), mul_one]
    have hU : UU m (M + 1) * (1 - X ^ (M + 1)) = X ^ (M + 1) * PP M * BB m (M + 1) := by
      unfold UU
      calc X ^ (M + 1) * PP (M + 1) * BB m (M + 1) * (1 - X ^ (M + 1))
          = X ^ (M + 1) * (PP (M + 1) * (1 - X ^ (M + 1))) * BB m (M + 1) := by ring
        _ = X ^ (M + 1) * PP M * BB m (M + 1) := by rw [hP]
    have hB : BB m (M + 1) = (1 + X ^ (m + 1)) * ∏ j ∈ range M, (1 + (X : PowerSeries ℤ) ^ (m + 2 + j)) := by
      unfold BB
      rw [Finset.prod_range_succ']
      have : (∏ i ∈ range M, (1 + (X : PowerSeries ℤ) ^ (m + 1 + (i + 1)))) =
          ∏ j ∈ range M, (1 + (X : PowerSeries ℤ) ^ (m + 2 + j)) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        congr 2
        omega
      rw [this]
      simp only [Nat.add_zero]
      ring
    have hR : RR m M = (∏ j ∈ range M, (1 + (X : PowerSeries ℤ) ^ (m + 2 + j))) * PP M := rfl
    have hRsucc : RR m (M + 1) * (1 - X ^ (M + 1)) =
        (∏ j ∈ range M, (1 + (X : PowerSeries ℤ) ^ (m + 2 + j))) * (1 + X ^ (m + 2 + M)) * PP M := by
      unfold RR
      rw [Finset.prod_range_succ]
      calc (∏ j ∈ range M, (1 + (X : PowerSeries ℤ) ^ (m + 2 + j))) * (1 + X ^ (m + 2 + M)) * PP (M + 1) * (1 - X ^ (M + 1))
          = (∏ j ∈ range M, (1 + (X : PowerSeries ℤ) ^ (m + 2 + j))) * (1 + X ^ (m + 2 + M)) * (PP (M + 1) * (1 - X ^ (M + 1))) := by ring
        _ = _ := by rw [hP]
    have hPS : PS m (M + 1) = PS m M + UU m (M + 1) := by
      unfold PS
      rw [Finset.sum_range_succ]
    have key : PS m (M + 1) * (1 - X ^ (M + 1)) = RR m (M + 1) * (1 - X ^ (M + 1)) := by
      rw [hPS, add_mul, ih, hU, hRsucc, hB]
      unfold RR
      ring
    have hunit : (1 - (X : PowerSeries ℤ) ^ (M + 1)) * tripodGeometric 1 (M + 1) = 1 := by
      rw [mul_comm]; exact geom_one (M + 1) (by omega)
    calc PS m (M + 1) = PS m (M + 1) * ((1 - X ^ (M + 1)) * tripodGeometric 1 (M + 1)) := by rw [hunit, mul_one]
      _ = (PS m (M + 1) * (1 - X ^ (M + 1))) * tripodGeometric 1 (M + 1) := by ring
      _ = (RR m (M + 1) * (1 - X ^ (M + 1))) * tripodGeometric 1 (M + 1) := by rw [key]
      _ = RR m (M + 1) * ((1 - X ^ (M + 1)) * tripodGeometric 1 (M + 1)) := by ring
      _ = RR m (M + 1) := by rw [hunit, mul_one]

lemma TN_split (r L : ℕ) : TN 1 (r + L) = PN r * TN (r + 1) L := by
  unfold TN PN
  rw [prod_range_add']
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    omega
  · refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    omega

lemma TP_split (r L : ℕ) : TP 1 (r + L) = PP r * TP (r + 1) L := by
  unfold TP PP
  rw [prod_range_add']
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    omega
  · refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    omega

lemma TN_eq_QN_mul (r L : ℕ) : TN (r + 1) L = QN r * TN 1 (r + L) := by
  rw [TN_split, ← mul_assoc, mul_comm (QN r) (PN r)]
  have : PN r * QN r = 1 := PN_mul_QN r
  rw [this, one_mul]

lemma TN_agree_extend (s L L' D : ℕ) (hL : D < L) (hLL : L ≤ L') : Agree D (TN s L') (TN s L) := by
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hLL
  rw [hb]
  unfold TN
  rw [prod_range_add']
  have hone : Agree D (∏ j ∈ range b, tripodGeometric (-1) (s + (L + j))) (∏ j ∈ range b, (1 : PowerSeries ℤ)) := by
    apply Agree.prod
    intro j _
    apply geom_high
    omega
  have := Agree.mul_left (k := ∏ j ∈ range L, tripodGeometric (-1) (s + j)) (by simpa using hone)
  simpa using this

lemma TP_agree_extend (s L L' D : ℕ) (hL : D < L) (hLL : L ≤ L') : Agree D (TP s L') (TP s L) := by
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hLL
  rw [hb]
  unfold TP
  rw [prod_range_add']
  have hone : Agree D (∏ j ∈ range b, tripodGeometric 1 (s + (L + j))) (∏ j ∈ range b, (1 : PowerSeries ℤ)) := by
    apply Agree.prod
    intro j _
    apply geom_high
    omega
  have := Agree.mul_left (k := ∏ j ∈ range L, tripodGeometric 1 (s + j)) (by simpa using hone)
  simpa using this

lemma TN_trunc_eq (r D : ℕ) : Agree D (TN (r + 1) (D + 1)) (QN r * TN 1 (D + 1)) := by
  rw [TN_eq_QN_mul]
  apply Agree.mul_left
  by_cases h : D + 1 ≤ r + (D + 1)
  · exact TN_agree_extend 1 (D + 1) (r + (D + 1)) D (by omega) h
  · omega

lemma QN_eq_mul_BB (m n : ℕ) : QN (m + n) = QN m * BB m n := by
  rw [QN_add]
  rfl

lemma UN_eq_BB_shift (m L : ℕ) : UN (m + 2) L = ∏ j ∈ range L, (1 + (X : PowerSeries ℤ) ^ (m + 2 + j)) := rfl

lemma RR_agree (m D : ℕ) : Agree D (RR m D) ((∏ j ∈ range (D + 1), (1 + (X : PowerSeries ℤ) ^ (m + 2 + j))) * TP 1 (D + 1)) := by
  unfold RR
  have h1 : Agree D (∏ j ∈ range D, (1 + (X : PowerSeries ℤ) ^ (m + 2 + j)))
      (∏ j ∈ range (D + 1), (1 + (X : PowerSeries ℤ) ^ (m + 2 + j))) := by
    rw [Finset.prod_range_succ]
    have hh : Agree D (1 + (X : PowerSeries ℤ) ^ (m + 2 + D)) 1 := by
      intro t ht
      rw [map_add, coeff_one]
      have : coeff t ((X : PowerSeries ℤ) ^ (m + 2 + D)) = 0 := by
        rw [coeff_X_pow, ite_eq_right (by omega)]
      rw [this, add_zero]
    have := Agree.mul_left (k := ∏ j ∈ range D, (1 + (X : PowerSeries ℤ) ^ (m + 2 + j))) hh
    simpa using this.symm
  have h2 : Agree D (PP D) (TP 1 (D + 1)) := by
    have hPP : PP D = TP 1 D := by
      unfold PP TP
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 1
      omega
    rw [hPP]
    unfold TP
    rw [Finset.prod_range_succ]
    have hh : Agree D (tripodGeometric 1 (1 + D)) 1 := geom_high 1 (1 + D) D (by omega)
    have := Agree.mul_left (k := ∏ j ∈ range D, tripodGeometric 1 (1 + j)) hh
    simpa using this.symm
  exact h1.mul h2

lemma inner_sum (m D : ℕ) :
    Agree D (∑ n ∈ range (D + 1), (X : PowerSeries ℤ) ^ (m + n) * PN m * PP n * TN (m + n + 1) (D + 1))
      (X ^ m * PN m * QN m * TN 1 (D + 1) * PS m D) := by
  have hterm : ∀ n ∈ range (D + 1),
      Agree D ((X : PowerSeries ℤ) ^ (m + n) * PN m * PP n * TN (m + n + 1) (D + 1))
        (X ^ m * PN m * QN m * TN 1 (D + 1) * UU m n) := by
    intro n _
    have ht := TN_trunc_eq (m + n) D
    have h1 := Agree.mul_left (k := (X : PowerSeries ℤ) ^ (m + n) * PN m * PP n) ht
    refine h1.trans ?_
    rw [QN_eq_mul_BB]
    unfold UU
    rw [pow_add]
    intro t ht
    congr 1
    ring
  refine (Agree.sum _ hterm).trans ?_
  rw [← Finset.mul_sum]
  exact Agree.refl _ _

lemma TN1_eq_PN (L : ℕ) : TN 1 L = PN L := by
  unfold TN PN
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  omega

lemma UN1_eq_QN (L : ℕ) : UN 1 L = QN L := by
  unfold UN QN
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 2
  omega

lemma TN1_mul_QN (L : ℕ) : TN 1 L * QN L = 1 := by
  rw [TN1_eq_PN]; exact PN_mul_QN L

lemma plus_high (e D : ℕ) (h : D < e) : Agree D ((1 : PowerSeries ℤ) + X ^ e) 1 := by
  intro t ht
  rw [map_add, coeff_one]
  have : coeff t ((X : PowerSeries ℤ) ^ e) = 0 := by rw [coeff_X_pow, ite_eq_right (by omega)]
  rw [this, add_zero]

lemma UN_agree_short (r L L' D : ℕ) (hL : ∀ j, L ≤ j → D < r + j) (hLL : L ≤ L') :
    Agree D (UN r L') (UN r L) := by
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hLL
  rw [hb]
  unfold UN
  rw [prod_range_add']
  have hone : Agree D (∏ j ∈ range b, ((1 : PowerSeries ℤ) + X ^ (r + (L + j)))) (∏ j ∈ range b, (1 : PowerSeries ℤ)) := by
    apply Agree.prod
    intro j _
    exact plus_high _ _ (hL _ (by omega))
  have := Agree.mul_left (k := ∏ j ∈ range L, ((1 : PowerSeries ℤ) + X ^ (r + j))) (by simpa using hone)
  simpa using this

lemma QN_succ (k : ℕ) : QN (k + 1) = QN k * (1 + X ^ (k + 1)) := by
  unfold QN; rw [Finset.prod_range_succ]

lemma cancel_neg (m D : ℕ) (hm : m ≤ D) :
    Agree D (QN m * TN 1 (D + 1) * UN (m + 2) (D + 1)) (tripodGeometric (-1) (m + 1)) := by
  have hsplit : QN (D + 1) = QN (m + 1) * UN (m + 2) (D - m) := by
    have hd : D + 1 = (m + 1) + (D - m) := by omega
    conv_lhs => rw [hd]
    rw [QN_add]
    rfl
  have hU : Agree D (UN (m + 2) (D + 1)) (UN (m + 2) (D - m)) := by
    apply UN_agree_short
    · intro j hj
      omega
    · omega
  have h1 : TN 1 (D + 1) * (QN m * (1 + X ^ (m + 1)) * UN (m + 2) (D - m)) = 1 := by
    have := TN1_mul_QN (D + 1)
    rw [hsplit, QN_succ] at this
    exact this
  have hneg := geom_neg (m + 1) (by omega)
  have hmain : QN m * TN 1 (D + 1) * UN (m + 2) (D - m) = tripodGeometric (-1) (m + 1) := by
    calc QN m * TN 1 (D + 1) * UN (m + 2) (D - m)
        = QN m * TN 1 (D + 1) * UN (m + 2) (D - m) * (tripodGeometric (-1) (m + 1) * (1 + X ^ (m + 1))) := by
          rw [hneg, mul_one]
      _ = (TN 1 (D + 1) * (QN m * (1 + X ^ (m + 1)) * UN (m + 2) (D - m))) * tripodGeometric (-1) (m + 1) := by ring
      _ = tripodGeometric (-1) (m + 1) := by rw [h1, one_mul]
  have := Agree.mul_left (k := QN m * TN 1 (D + 1)) hU
  rw [hmain] at this
  exact this

lemma Xpow_mul_high (k D : ℕ) (hk : D < k) (f : PowerSeries ℤ) : Agree D ((X : PowerSeries ℤ) ^ k * f) 0 := by
  intro t ht
  rw [coeff_X_pow_mul', ite_eq_right (by omega), map_zero]

lemma PP_eq_TP (k : ℕ) : PP k = TP 1 k := by
  unfold PP TP
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  omega

lemma TP_succ_head (r L : ℕ) : TP r (L + 1) = tripodGeometric 1 r * TP (r + 1) L := by
  unfold TP
  rw [Finset.prod_range_succ']
  have : (∏ j ∈ range L, tripodGeometric 1 (r + (j + 1))) = ∏ j ∈ range L, tripodGeometric 1 (r + 1 + j) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    omega
  rw [this, Nat.add_zero]
  ring

lemma TP_agree_tail (m D : ℕ) : Agree D (TP 1 (D + 1)) (PP m * tripodGeometric 1 (m + 1) * TP (m + 2) (D + 1)) := by
  have hsplit : TP 1 (m + (D + 1)) = PP m * TP (m + 1) (D + 1) := TP_split m (D + 1)
  have hext : Agree D (TP 1 (m + (D + 1))) (TP 1 (D + 1)) :=
    TP_agree_extend 1 (D + 1) (m + (D + 1)) D (by omega) (by omega)
  have hhead : TP (m + 1) (D + 1) = tripodGeometric 1 (m + 1) * TP (m + 2) D := TP_succ_head (m + 1) D
  have htail : Agree D (TP (m + 2) D) (TP (m + 2) (D + 1)) := by
    unfold TP
    rw [Finset.prod_range_succ]
    have hh : Agree D (tripodGeometric 1 (m + 2 + D)) 1 := geom_high 1 _ _ (by omega)
    have := Agree.mul_left (k := ∏ j ∈ range D, tripodGeometric 1 (m + 2 + j)) hh
    simpa using this.symm
  have hcomb : TP 1 (m + (D + 1)) = PP m * tripodGeometric 1 (m + 1) * TP (m + 2) D := by
    rw [hsplit, hhead]; ring
  rw [hcomb] at hext
  refine hext.symm.trans ?_
  exact Agree.mul_left (k := PP m * tripodGeometric 1 (m + 1)) htail


lemma PN_mul_PP (m : ℕ) : PN m * PP m = ∏ j ∈ range m, tripodGeometric 1 (2 * (j + 1)) := by
  unfold PN PP
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_comm]
  exact geom_pair (j + 1) (by omega)

lemma even_succ (m : ℕ) : (∏ j ∈ range (m + 1), tripodGeometric 1 (2 * (j + 1))) =
    (∏ j ∈ range m, tripodGeometric 1 (2 * (j + 1))) * tripodGeometric 1 (2 * m + 2) := by
  rw [Finset.prod_range_succ]
  congr 2

lemma inner_eq (m D : ℕ) (hm : m ≤ D) :
    Agree D (∑ n ∈ range (D + 1), (X : PowerSeries ℤ) ^ (m + n) * PN m * PP n * TN (m + n + 1) (D + 1))
      ((X : PowerSeries ℤ) ^ m * (∏ j ∈ range (m + 1), tripodGeometric 1 (2 * (j + 1))) * TP (m + 2) (D + 1)) := by
  refine (inner_sum m D).trans ?_
  rw [qbinom_fin]
  have hRR := RR_agree m D
  have h1 := Agree.mul_left (k := (X : PowerSeries ℤ) ^ m * PN m * QN m * TN 1 (D + 1)) hRR
  refine h1.trans ?_
  have hc := cancel_neg m D hm
  have hp := TP_agree_tail m D
  have hpair := geom_pair (m + 1) (by omega)
  have hstep : 2 * (m + 1) = 2 * m + 2 := by omega
  rw [hstep] at hpair
  -- rearrange
  have eq1 : (X : PowerSeries ℤ) ^ m * PN m * QN m * TN 1 (D + 1) *
      ((∏ j ∈ range (D + 1), (1 + (X : PowerSeries ℤ) ^ (m + 2 + j))) * TP 1 (D + 1))
      = (X ^ m * PN m) * (QN m * TN 1 (D + 1) * UN (m + 2) (D + 1)) * TP 1 (D + 1) := by
    unfold UN
    ring
  rw [eq1]
  have h2 := Agree.mul (Agree.mul_left (k := (X : PowerSeries ℤ) ^ m * PN m) hc) (Agree.refl D (TP 1 (D + 1)))
  refine h2.trans ?_
  have h3 := Agree.mul_left (k := (X : PowerSeries ℤ) ^ m * PN m * tripodGeometric (-1) (m + 1)) hp
  refine h3.trans ?_
  intro t ht
  congr 1
  rw [even_succ, ← PN_mul_PP, ← hpair]
  ring

lemma trunc_eq (D : ℕ) : tripodTrunc 1 1 1 (-1) 1 (-1) D =
    ∑ m ∈ range (D + 1), ∑ n ∈ range (D + 1),
      (X : PowerSeries ℤ) ^ (m + n) * PN m * PP n * TN (m + n + 1) (D + 1) := by
  unfold tripodTrunc
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  simp only [one_mul]
  unfold PN PP TN
  ring_nf

lemma expansion_eq (D : ℕ) : tripodExpansion D =
    ∑ m ∈ range (D + 1),
      (X : PowerSeries ℤ) ^ m * (∏ j ∈ range (m + 1), tripodGeometric 1 (2 * (j + 1))) * TP (m + 2) (D + 1) := by
  unfold tripodExpansion
  refine Finset.sum_congr rfl fun m _ => ?_
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro D
  unfold tripodCoeff
  rw [trunc_eq, expansion_eq]
  have h : Agree D
      (∑ m ∈ range (D + 1), ∑ n ∈ range (D + 1),
        (X : PowerSeries ℤ) ^ (m + n) * PN m * PP n * TN (m + n + 1) (D + 1))
      (∑ m ∈ range (D + 1),
        (X : PowerSeries ℤ) ^ m * (∏ j ∈ range (m + 1), tripodGeometric 1 (2 * (j + 1))) * TP (m + 2) (D + 1)) := by
    apply Agree.sum
    intro m hm
    have hmD : m ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    exact inner_eq m D hmD
  exact h D le_rfl
