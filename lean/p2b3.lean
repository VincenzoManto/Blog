import Mathlib

/-!
# Congettura di Erdős: cifre ternarie delle potenze di 2

NOTA: Lean non è installato in questo ambiente, quindi NIENTE qui è stato compilato.
Le dimostrazioni sono scritte con cura ma vanno verificate (e probabilmente ritoccate).
Il teorema principale resta un problema aperto (`sorry`).
-/

/-- `m` non ha cifra 2 in base 3. -/
def NoTwo (m : ℕ) : Prop := 2 ∉ Nat.digits 3 m

/-- Congettura (APERTA). Verificata per calcolo fino a n ≈ 5.9·10²¹ (Saye 2022). -/
theorem erdos_powers_of_two_base3 (n : ℕ) (hn : 8 < n) : ¬ NoTwo (2 ^ n) := by
  sorry

/-! ## Fase 1a: lemma strutturale -/

lemma noTwo_iff (m : ℕ) (hm : 0 < m) : NoTwo m ↔ m % 3 ≠ 2 ∧ NoTwo (m / 3) := by
  unfold NoTwo
  rw [Nat.digits_def' (by norm_num) hm, List.mem_cons]
  constructor
  · intro h
    have h' := not_or.mp h
    exact ⟨fun h2 => h'.1 h2.symm, h'.2⟩
  · rintro ⟨h1, h2⟩ h
    rcases h with h | h
    · exact h1 h.symm
    · exact h2 h

/-! ## Fase 1b: periodicità di 2ⁿ modulo 3ᵏ (periodo 2·3^(k-1)) -/

lemma pow_two_periodic (k n : ℕ) (hk : 0 < k) :
    2 ^ (n + 2 * 3 ^ (k - 1)) ≡ 2 ^ n [MOD 3 ^ k] := by
  have hcop : Nat.Coprime 2 (3 ^ k) := Nat.Coprime.pow_right _ (by norm_num)
  have h := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime_pow Nat.prime_three hk] at h
  have e : 3 ^ (k - 1) * (3 - 1) = 2 * 3 ^ (k - 1) := by ring
  rw [e] at h
  rw [pow_add]
  simpa using Nat.ModEq.mul_left (2 ^ n) h

/-- Le prime k cifre di 2ⁿ dipendono solo da n mod 2·3^(k-1). -/
lemma pow_two_mod_periodic (k n : ℕ) (hk : 0 < k) :
    2 ^ (n % (2 * 3 ^ (k - 1))) ≡ 2 ^ n [MOD 3 ^ k] := by
  have hp : 0 < 2 * 3 ^ (k - 1) := by positivity
  conv_rhs => rw [← Nat.mod_add_div n (2 * 3 ^ (k - 1))]
  induction (n / (2 * 3 ^ (k - 1))) with
  | zero => simpa using Nat.ModEq.refl (2 ^ (n % (2 * 3 ^ (k - 1))))
  | succ q ih =>
    have := pow_two_periodic k (n % (2 * 3 ^ (k - 1)) + 2 * 3 ^ (k - 1) * q) hk
    calc 2 ^ (n % (2 * 3 ^ (k - 1))) ≡ 2 ^ (n % (2 * 3 ^ (k - 1)) + 2 * 3 ^ (k - 1) * q)
          [MOD 3 ^ k] := ih
      _ ≡ _ [MOD 3 ^ k] := by
          have h2 := this.symm
          rw [show n % (2 * 3 ^ (k - 1)) + 2 * 3 ^ (k - 1) * (q + 1)
              = n % (2 * 3 ^ (k - 1)) + 2 * 3 ^ (k - 1) * q + 2 * 3 ^ (k - 1) by ring]
          exact h2

/-! ## Fase 1c: verifica finita calcolabile dal kernel

`Nat.digits` è definita per ricorsione ben fondata e `decide` può non ridurla;
usiamo una versione con carburante strutturale e dimostriamo l'equivalenza. -/

def hasTwo : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, m => if m = 0 then false else if m % 3 = 2 then true else hasTwo f (m / 3)

lemma hasTwo_iff : ∀ f m : ℕ, m ≤ f → (hasTwo f m = true ↔ 2 ∈ Nat.digits 3 m) := by
  intro f
  induction f with
  | zero =>
    intro m hm
    have : m = 0 := by omega
    subst this
    simp [hasTwo]
  | succ f ih =>
    intro m hm
    by_cases h0 : m = 0
    · subst h0; simp [hasTwo]
    · have hm0 : 0 < m := Nat.pos_of_ne_zero h0
      have hdiv : m / 3 ≤ f := by omega
      rw [Nat.digits_def' (by norm_num) hm0, List.mem_cons]
      by_cases h2 : m % 3 = 2
      · simp [hasTwo, h0, h2]
      · have := ih (m / 3) hdiv
        simp [hasTwo, h0, h2, this, Ne.symm h2]

/-- n = 8 è un'eccezione genuina (256 = 100111₃). -/
example : hasTwo (2 ^ 8) (2 ^ 8) = false := by decide +kernel

/-- Verifica finita (NON è una dimostrazione della congettura). -/
example : ∀ n ∈ Finset.Icc 9 300, hasTwo (2 ^ n) (2 ^ n) = true := by decide +kernel

/-! ## Riduzioni teoriche (nessun calcolo numerico)

(1) n dispari ⇒ 2ⁿ ha ultima cifra 2.
(2) 2^(2s) = 4^s e 4^s = 3·R_s + 1, quindi 4^s ha una cifra 2 ⇔ R_s = (4^s-1)/3 ce l'ha.
(3) s ↦ R_s mod 3^m è ben definita modulo 3^m (periodo 3^m). -/

/-! ### (1) esponenti dispari -/

lemma two_pow_odd_mod (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  rw [pow_succ, pow_mul]
  simp [Nat.mul_mod, Nat.pow_mod]

lemma not_noTwo_of_odd (n : ℕ) (hn : n % 2 = 1) : ¬ NoTwo (2 ^ n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  intro h
  have h1 := ((noTwo_iff _ (by positivity)).1 h).1
  exact h1 (two_pow_odd_mod k)

/-! ### (2) repunit in base 4 -/

/-- R s = 1 + 4 + ... + 4^(s-1) = (4^s - 1)/3. -/
def R : ℕ → ℕ
  | 0 => 0
  | s + 1 => 4 * R s + 1

lemma R_spec (s : ℕ) : 3 * R s + 1 = 4 ^ s := by
  induction s with
  | zero => simp [R]
  | succ s ih =>
    show 3 * (4 * R s + 1) + 1 = 4 ^ (s + 1)
    rw [pow_succ, ← ih]
    ring

lemma noTwo_four_pow_iff (s : ℕ) : NoTwo (4 ^ s) ↔ NoTwo (R s) := by
  have h := R_spec s
  rw [noTwo_iff _ (by positivity)]
  have h1 : 4 ^ s % 3 = 1 := by
    generalize 4 ^ s = x at h ⊢
    omega
  have h2 : 4 ^ s / 3 = R s := by
    generalize 4 ^ s = x at h ⊢
    omega
  rw [h1, h2]
  simp

lemma noTwo_two_pow_even_iff (s : ℕ) : NoTwo (2 ^ (2 * s)) ↔ NoTwo (R s) := by
  rw [pow_mul]
  norm_num
  exact noTwo_four_pow_iff s

/-- La congettura è equivalente a: per ogni s > 4, R_s ha una cifra 2. -/
theorem erdos_of_repunit (H : ∀ s : ℕ, 4 < s → ¬ NoTwo (R s)) :
    ∀ n : ℕ, 8 < n → ¬ NoTwo (2 ^ n) := by
  intro n hn
  by_cases hp : n % 2 = 1
  · exact not_noTwo_of_odd n hp
  · obtain ⟨s, rfl⟩ : ∃ s, n = 2 * s := ⟨n / 2, by omega⟩
    rw [noTwo_two_pow_even_iff]
    exact H s (by omega)

/-! ### (3) buona definizione di R_s modulo 3^m -/

lemma lift_cube (j : ℕ) (a : ℤ) (h : (3 : ℤ) ^ (j + 1) ∣ a - 1) :
    (3 : ℤ) ^ (j + 2) ∣ a ^ 3 - 1 := by
  obtain ⟨t, ht⟩ := h
  have ha : a = 1 + 3 ^ (j + 1) * t := by linarith
  subst ha
  exact ⟨t + 3 ^ (j + 1) * t ^ 2 + 3 ^ (2 * j + 1) * t ^ 3, by ring⟩

lemma four_pow_cube (m : ℕ) : (3 : ℤ) ^ (m + 1) ∣ 4 ^ (3 ^ m) - 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h := lift_cube m _ ih
    rw [pow_succ 3 m, pow_mul]
    exact h

lemma R_periodic (m s : ℕ) : R s ≡ R (s + 3 ^ m) [MOD 3 ^ m] := by
  rw [Nat.modEq_iff_dvd]
  have h1 : (3 : ℤ) * (R s : ℤ) + 1 = 4 ^ s := by exact_mod_cast R_spec s
  have h2 : (3 : ℤ) * (R (s + 3 ^ m) : ℤ) + 1 = 4 ^ (s + 3 ^ m) := by
    exact_mod_cast R_spec (s + 3 ^ m)
  obtain ⟨c, hc⟩ := four_pow_cube m
  have h3 : (3 : ℤ) * ((R (s + 3 ^ m) : ℤ) - R s) = 4 ^ s * (4 ^ (3 ^ m) - 1) := by
    linear_combination h2 - h1
  rw [hc] at h3
  have h4 : (3 : ℤ) * ((R (s + 3 ^ m) : ℤ) - R s) = 3 * (3 ^ m * (4 ^ s * c)) := by
    rw [h3]; ring
  have h5 := mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) h4
  exact ⟨4 ^ s * c, by push_cast; exact h5⟩

/-! ### (4) valutazione 3-adica esatta e ordine di 4 modulo 3^(m+1) -/

/-- 4^(3^m) = 1 + 3^(m+1)·t con 3 ∤ t (lifting the exponent, caso elementare). -/
lemma exact_val : ∀ m : ℕ, ∃ t : ℤ, (4 : ℤ) ^ (3 ^ m) = 1 + 3 ^ (m + 1) * t ∧ ¬ (3 : ℤ) ∣ t := by
  intro m
  induction m with
  | zero => exact ⟨1, by norm_num, by norm_num⟩
  | succ m ih =>
    obtain ⟨t, ht, h3⟩ := ih
    refine ⟨t + (3 ^ (m + 1) * t ^ 2 + 3 ^ (2 * m + 1) * t ^ 3), ?_, ?_⟩
    · rw [pow_succ 3 m, pow_mul, ht]
      ring
    · intro hd
      apply h3
      have hX : (3 : ℤ) ∣ 3 ^ (m + 1) * t ^ 2 + 3 ^ (2 * m + 1) * t ^ 3 :=
        ⟨3 ^ m * t ^ 2 + 3 ^ (2 * m) * t ^ 3, by ring⟩
      exact (dvd_add_left hX).1 hd

/-- 4 ha ordine esattamente 3^m in (ℤ/3^(m+1))ˣ. -/
lemma order_four (m : ℕ) : orderOf (4 : ZMod (3 ^ (m + 1))) = 3 ^ m := by
  have h1 : (4 : ZMod (3 ^ (m + 1))) ^ (3 ^ m) = 1 := by
    have hd := four_pow_cube m
    have hz : (((4 : ℤ) ^ (3 ^ m) - 1 : ℤ) : ZMod (3 ^ (m + 1))) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast hd
    push_cast at hz
    exact sub_eq_zero.1 hz
  obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 (orderOf_dvd_of_pow_eq_one h1)
  by_contra hne
  have hjm : j < m := lt_of_le_of_ne hj (fun h => hne (by rw [hj', h]))
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h2 : (4 : ZMod (3 ^ (m' + 1 + 1))) ^ (3 ^ m') = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.1
    rw [hj']
    exact pow_dvd_pow 3 (by omega)
  obtain ⟨t, ht, h3⟩ := exact_val m'
  have hz : (((4 : ℤ) ^ (3 ^ m') - 1 : ℤ) : ZMod (3 ^ (m' + 1 + 1))) = 0 := by
    push_cast
    rw [h2]
    simp
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ht] at hz
  have h4 : (3 : ℤ) ^ (m' + 1 + 1) ∣ 3 ^ (m' + 1) * t := by
    have := hz
    push_cast at this
    simpa using this
  rw [pow_succ, mul_dvd_mul_iff_left (by positivity)] at h4
  exact h3 h4

/-- Iniettività: R_s ≡ R_t (mod 3^m) ⇒ s ≡ t (mod 3^m).
    Insieme a `R_periodic`, s ↦ R_s mod 3^m è una biiezione di ℤ/3^m. -/
lemma R_inj (m s t : ℕ) (h : R s ≡ R t [MOD 3 ^ m]) : s ≡ t [MOD 3 ^ m] := by
  have a : (3 : ℤ) * (R s : ℤ) + 1 = 4 ^ s := by exact_mod_cast R_spec s
  have b : (3 : ℤ) * (R t : ℤ) + 1 = 4 ^ t := by exact_mod_cast R_spec t
  have h1 : (3 : ℤ) * ((R t : ℤ) - R s) = 4 ^ t - 4 ^ s := by
    linear_combination b - a
  obtain ⟨c, hc⟩ := Nat.modEq_iff_dvd.1 h
  push_cast at hc
  have hz : (((4 : ℤ) ^ t - 4 ^ s : ℤ) : ZMod (3 ^ (m + 1))) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨c, ?_⟩
    push_cast
    rw [← h1, hc]
    ring
  push_cast at hz
  have h4 : (4 : ZMod (3 ^ (m + 1))) ^ s = 4 ^ t := (sub_eq_zero.1 hz).symm
  have hu : IsUnit (4 : ZMod (3 ^ (m + 1))) :=
    (ZMod.isUnit_iff_coprime 4 (3 ^ (m + 1))).2 (Nat.Coprime.pow_right _ (by norm_num))
  have key : ∀ a b : ℕ, a ≤ b → (4 : ZMod (3 ^ (m + 1))) ^ a = 4 ^ b → a ≡ b [MOD 3 ^ m] := by
    intro a b hab he
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    have h5 : (4 : ZMod (3 ^ (m + 1))) ^ a * 4 ^ d = 4 ^ a * 1 := by
      rw [← pow_add, mul_one]
      exact he.symm
    have h6 : (4 : ZMod (3 ^ (m + 1))) ^ d = 1 := ((hu.pow a).mul_right_inj).1 h5
    have h7 : 3 ^ m ∣ d := by
      rw [← order_four m]
      exact orderOf_dvd_of_pow_eq_one h6
    exact (Nat.modEq_iff_dvd' (Nat.le_add_right a d)).2 (by simpa using h7)
  rcases le_total s t with hst | hts
  · exact key s t hst h4
  · exact (key t s hts h4.symm).symm

/-! ## (5) Bound di conteggio: #{s < N : R_s senza cifra 2} ≤ 2^m · (N/3^m + 1)

Con m ≈ log₃ N si ottiene O(N^(log₃ 2)) ≈ O(N^0.63): sublineare, non finito. -/

/-- Le cifre ternarie 0/1 di lunghezza m, costruite ricorsivamente. -/
def A : ℕ → Finset ℕ
  | 0 => {0}
  | m + 1 => (A m).image (fun r => 3 * r) ∪ (A m).image (fun r => 3 * r + 1)

lemma card_A (m : ℕ) : (A m).card ≤ 2 ^ m := by
  induction m with
  | zero => simp [A]
  | succ m ih =>
    show ((A m).image (fun r => 3 * r) ∪ (A m).image (fun r => 3 * r + 1)).card ≤ 2 ^ (m + 1)
    calc _ ≤ ((A m).image (fun r => 3 * r)).card + ((A m).image (fun r => 3 * r + 1)).card :=
          Finset.card_union_le _ _
      _ ≤ (A m).card + (A m).card := add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 2 ^ m + 2 ^ m := add_le_add ih ih
      _ = 2 ^ (m + 1) := by ring

lemma mem_A : ∀ m r : ℕ, r < 3 ^ m → (∀ i < m, (r / 3 ^ i) % 3 ≠ 2) → r ∈ A m := by
  intro m
  induction m with
  | zero =>
    intro r hr _
    have : r = 0 := by simpa using hr
    subst this
    simp [A]
  | succ m ih =>
    intro r hr hg
    have h0 : r % 3 ≠ 2 := by simpa using hg 0 (by omega)
    have hr' : r / 3 < 3 ^ m :=
      (Nat.div_lt_iff_lt_mul (by norm_num)).2 (by rw [pow_succ] at hr; exact hr)
    have hg' : ∀ i < m, (r / 3 / 3 ^ i) % 3 ≠ 2 := by
      intro i hi
      have := hg (i + 1) (by omega)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul] at this
    have hmem := ih (r / 3) hr' hg'
    have hc : r % 3 = 0 ∨ r % 3 = 1 := by omega
    simp only [A, Finset.mem_union, Finset.mem_image]
    rcases hc with hc | hc
    · exact Or.inl ⟨r / 3, hmem, by omega⟩
    · exact Or.inr ⟨r / 3, hmem, by omega⟩

/-- Se x non ha cifre 2, nessuna cifra (x / 3^i) % 3 vale 2. -/
lemma noTwo_digit : ∀ i x : ℕ, NoTwo x → (x / 3 ^ i) % 3 ≠ 2 := by
  intro i
  induction i with
  | zero =>
    intro x h
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · simpa using ((noTwo_iff x hx).1 h).1
  | succ i ih =>
    intro x h
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · have := ih (x / 3) ((noTwo_iff x hx).1 h).2
      rwa [pow_succ', ← Nat.div_div_eq_div_mul]

lemma digit_mod (x m i : ℕ) (h : i < m) : (x % 3 ^ m / 3 ^ i) % 3 = (x / 3 ^ i) % 3 := by
  have e : 3 ^ m = 3 ^ i * 3 ^ (m - i) := by
    rw [← pow_add]
    congr 1
    omega
  rw [e, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))

open Classical in
lemma block_card (m k : ℕ) :
    ((Finset.Ico (k * 3 ^ m) (k * 3 ^ m + 3 ^ m)).filter (fun s => NoTwo (R s))).card
      ≤ 2 ^ m := by
  have hP : 0 < 3 ^ m := by positivity
  refine le_trans (Finset.card_le_card_of_injOn (fun s => R s % 3 ^ m) ?_ ?_) (card_A m)
  · intro s hs
    have hn := (Finset.mem_filter.1 hs).2
    exact mem_A m _ (Nat.mod_lt _ hP)
      (fun i hi => by rw [digit_mod _ _ _ hi]; exact noTwo_digit i _ hn)
  · intro s hs s' hs' he
    have hs1 := Finset.mem_filter.1 hs
    have hs2 := Finset.mem_filter.1 hs'
    have hi1 := Finset.mem_Ico.1 hs1.1
    have hi2 := Finset.mem_Ico.1 hs2.1
    have hmod : R s ≡ R s' [MOD 3 ^ m] := he
    have hss : s % 3 ^ m = s' % 3 ^ m := R_inj m s s' hmod
    have d1 : s / 3 ^ m = k :=
      Nat.div_eq_of_lt_le hi1.1 (by rw [add_mul, one_mul]; exact hi1.2)
    have d2 : s' / 3 ^ m = k :=
      Nat.div_eq_of_lt_le hi2.1 (by rw [add_mul, one_mul]; exact hi2.2)
    calc s = 3 ^ m * (s / 3 ^ m) + s % 3 ^ m := (Nat.div_add_mod s _).symm
      _ = 3 ^ m * (s' / 3 ^ m) + s' % 3 ^ m := by rw [d1, d2, hss]
      _ = s' := Nat.div_add_mod s' _

lemma range_add_split (a P : ℕ) :
    Finset.range (a + P) = Finset.range a ∪ Finset.Ico a (a + P) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
  omega

open Classical in
lemma count_blocks (m q : ℕ) :
    ((Finset.range (q * 3 ^ m)).filter (fun s => NoTwo (R s))).card ≤ 2 ^ m * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [add_mul, one_mul, range_add_split, Finset.filter_union]
    calc _ ≤ ((Finset.range (q * 3 ^ m)).filter (fun s => NoTwo (R s))).card
          + ((Finset.Ico (q * 3 ^ m) (q * 3 ^ m + 3 ^ m)).filter (fun s => NoTwo (R s))).card :=
          Finset.card_union_le _ _
      _ ≤ 2 ^ m * q + 2 ^ m := add_le_add ih (block_card m q)
      _ = 2 ^ m * (q + 1) := by ring

open Classical in
/-- BOUND DI CONTEGGIO. Per ogni N e m:
    #{s < N : R_s non ha cifre 2} ≤ 2^m · (N/3^m + 1).
    Scegliendo 3^m ≤ N < 3^(m+1) si ottiene ≤ 4·2^m ≤ 4·N^(log₃ 2). -/
theorem count_bound (N m : ℕ) :
    ((Finset.range N).filter (fun s => NoTwo (R s))).card ≤ 2 ^ m * (N / 3 ^ m + 1) := by
  have hP : 0 < 3 ^ m := by positivity
  have h1 := Nat.div_add_mod' N (3 ^ m)
  have h2 := Nat.mod_lt N hP
  have hN : N ≤ (N / 3 ^ m + 1) * 3 ^ m := by
    rw [add_mul, one_mul]
    linarith
  calc _ ≤ ((Finset.range ((N / 3 ^ m + 1) * 3 ^ m)).filter (fun s => NoTwo (R s))).card :=
        Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.range_mono hN))
    _ ≤ 2 ^ m * (N / 3 ^ m + 1) := count_blocks m _

/-! ## (6) Nessuna terna x, 4x, 16x senza cifre 2

Moltiplicare per 4 e' un trasduttore sulle cifre ternarie con riporto. Il passo chiave e'
elementare: se x = 3a + 1, allora 4x = 3(4a+1) + 1 e 16x = 3(16a+5) + 1, e nessuna delle
tre quantita' a, 4a+1, 16a+5 puo' avere residuo "buono" mod 3 contemporaneamente. -/

lemma noTwo_mod (m : ℕ) (h : NoTwo m) : m % 3 ≠ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact ((noTwo_iff m hm).1 h).1

lemma noTwo_div (m : ℕ) (h : NoTwo m) : NoTwo (m / 3) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using h
  · exact ((noTwo_iff m hm).1 h).2

/-- a, 4a+1, 16a+5 non possono essere tutti senza cifra 2:
    a % 3 = 0 rovina 16a+5 (≡ 2), a % 3 = 1 rovina 4a+1 (≡ 2), a % 3 = 2 rovina a. -/
lemma no_triple_aux (a : ℕ) : ¬ (NoTwo a ∧ NoTwo (4 * a + 1) ∧ NoTwo (16 * a + 5)) := by
  rintro ⟨h1, h2, h3⟩
  have e1 := noTwo_mod _ h1
  have e2 := noTwo_mod _ h2
  have e3 := noTwo_mod _ h3
  have h : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases h with h | h | h
  · exact e3 (by omega)
  · exact e2 (by omega)
  · exact e1 h

/-- Per x > 0, almeno uno tra x, 4x, 16x ha una cifra 2 in base 3. -/
theorem no_triple : ∀ x : ℕ, 0 < x → ¬ (NoTwo x ∧ NoTwo (4 * x) ∧ NoTwo (16 * x)) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rintro hx ⟨h1, h2, h3⟩
    have e1 := noTwo_mod _ h1
    have hcase : x % 3 = 0 ∨ x % 3 = 1 := by omega
    rcases hcase with hc | hc
    · -- x = 3z: le cifre di x, 4x, 16x sono quelle di z, 4z, 16z con uno 0 in fondo
      obtain ⟨z, rfl⟩ : ∃ z, x = 3 * z := ⟨x / 3, by omega⟩
      have hz : 0 < z := by omega
      have a1 : NoTwo z := by
        have := noTwo_div _ h1
        rwa [show 3 * z / 3 = z by omega] at this
      have a2 : NoTwo (4 * z) := by
        have := noTwo_div _ h2
        rwa [show 4 * (3 * z) / 3 = 4 * z by omega] at this
      have a3 : NoTwo (16 * z) := by
        have := noTwo_div _ h3
        rwa [show 16 * (3 * z) / 3 = 16 * z by omega] at this
      exact ih z (by omega) hz ⟨a1, a2, a3⟩
    · -- x = 3a + 1
      have a1 : NoTwo (x / 3) := noTwo_div _ h1
      have a2 : NoTwo (4 * (x / 3) + 1) := by
        have := noTwo_div _ h2
        rwa [show 4 * x / 3 = 4 * (x / 3) + 1 by omega] at this
      have a3 : NoTwo (16 * (x / 3) + 5) := by
        have := noTwo_div _ h3
        rwa [show 16 * x / 3 = 16 * (x / 3) + 5 by omega] at this
      exact no_triple_aux (x / 3) ⟨a1, a2, a3⟩

/-- Tre esponenti pari consecutivi n, n+2, n+4 non possono essere tutti eccezionali. -/
theorem no_three_consecutive_even (n : ℕ) :
    ¬ (NoTwo (2 ^ n) ∧ NoTwo (2 ^ (n + 2)) ∧ NoTwo (2 ^ (n + 4))) := by
  rintro ⟨h1, h2, h3⟩
  have e2 : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
  have e4 : 2 ^ (n + 4) = 16 * 2 ^ n := by ring
  rw [e2] at h2
  rw [e4] at h3
  exact no_triple (2 ^ n) (by positivity) ⟨h1, h2, h3⟩
