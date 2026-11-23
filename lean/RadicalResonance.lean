import Mathlib

/-!
Verifica formale dei claim di "Structural boundaries, partitions and resonance of
radical-prime multiplicative sequences".
NOTA: scritto senza poter compilare in locale. Le parti `native_decide` sono controlli
numerici limitati (usano l'assioma Lean.ofReduceBool), non dimostrazioni generali.
-/

/-- rad(k) = prodotto dei primi distinti (A007947). -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p
/-- ω(k) (A001221). -/
def smallOmega (n : ℕ) : ℕ := n.primeFactors.card
/-- Ω(k) (A001222). -/
def bigOmega (n : ℕ) : ℕ := n.primeFactorsList.length

/-- Numero powerful (A001694). -/
def Powerful (n : ℕ) : Prop := ∀ p, p.Prime → p ∣ n → p ^ 2 ∣ n
/-- Squaremid (A332785): ne' squarefree ne' powerful. -/
def Squaremid (n : ℕ) : Prop := 0 < n ∧ ¬ Squarefree n ∧ ¬ Powerful n

/-! ## Lemmi di base -/

lemma rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _ hq =>(Nat.prime_of_mem_primeFactors hq).pos

lemma rad_dvd (n : ℕ) : rad n ∣ n := Nat.prod_primeFactors_dvd n

lemma kernel_spec (n : ℕ) : rad n * (n / rad n) = n := Nat.mul_div_cancel' (rad_dvd n)

lemma kernel_eq {n f : ℕ} (h : n = rad n * f) : n / rad n = f := by
  have hp := rad_pos n
  calc n / rad n = rad n * f / rad n := by rw [← h]
    _ = f := Nat.mul_div_cancel_left f hp

lemma pos_of_resonant {n f : ℕ} (hn : n ≠ 0) (h : n = rad n * f) : 0 < f := by
  rcases Nat.eq_zero_or_pos f with h0 | h0
  · rw [h0, mul_zero] at h
    exact absurd h hn
  · exact h0

lemma bigOmega_eq_one_iff {n : ℕ} : bigOmega n = 1 ↔ n.Prime := by
  simpa [bigOmega, ArithmeticFunction.cardFactors_apply] using
    (ArithmeticFunction.cardFactors_eq_one_iff_prime (n := n))

/-- Lemma chiave: se p^a | n (a ≥ 1) allora p^(a-1) | n / rad n. -/
lemma pow_pred_dvd_kernel {n p a : ℕ} (hp : p.Prime) (hn : n ≠ 0) (ha : 1 ≤ a)
    (hpa : p ^ a ∣ n) : p ^ (a - 1) ∣ n / rad n := by
  have hpn : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_pow_self p (by omega)) hpa, hn⟩
  have hrad : rad n = p * ∏ x ∈ n.primeFactors.erase p, x :=
    (Finset.mul_prod_erase n.primeFactors (fun x => x) hpn).symm
  have hcop : Nat.Coprime p (∏ x ∈ n.primeFactors.erase p, x) := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have hex : ∃ q ∈ n.primeFactors.erase p, p ∣ q := hp.prime.exists_mem_finset_dvd hd
    obtain ⟨q, hq, hpq⟩ := hex
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
    have : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
    exact (Finset.ne_of_mem_erase hq) this.symm
  generalize (∏ x ∈ n.primeFactors.erase p, x) = R at hrad hcop
  generalize hK : n / rad n = K
  have hspec : rad n * K = n := by rw [← hK]; exact kernel_spec n
  have h2 : R * K * p = n := by
    calc R * K * p = p * R * K := by ring
      _ = rad n * K := by rw [hrad]
      _ = n := hspec
  have h1 : p ^ (a - 1) * p ∣ (R * K) * p := by
    have e : p ^ a = p ^ (a - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel ha]
    rw [← e, h2]; exact hpa
  have h3 : p ^ (a - 1) ∣ R * K := Nat.dvd_of_mul_dvd_mul_right hp.pos h1
  exact (Nat.Coprime.pow_left (a - 1) hcop).dvd_of_dvd_mul_left h3

/-- Inverso (caso a = 2): p | n / rad n  ⟹  p² | n. -/
lemma dvd_kernel_imp_sq {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) (h : p ∣ n / rad n) :
    p ^ 2 ∣ n := by
  have hpn : p ∣ n := dvd_trans h (Nat.div_dvd_of_dvd (rad_dvd n))
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
  have hr : p ∣ rad n := Finset.dvd_prod_of_mem (fun x => x) hmem
  have := mul_dvd_mul hr h
  rw [kernel_spec n] at this
  rw [sq]
  exact this

/-! ## §3  Il confine squarefree -/

/-- Gli unici squarefree k > 1 con k = rad(k)·Ω(k) sono i primi. -/
theorem squarefree_boundary {n : ℕ} (hsq : Squarefree n) (hn : 1 < n) :
    n = rad n * bigOmega n ↔ n.Prime := by
  have hrad : rad n = n := Nat.prod_primeFactors_of_squarefree hsq
  constructor
  · intro h
    rw [hrad] at h
    have hpos : 0 < n := by omega
    have h1 : bigOmega n = 1 := by
      have : n * bigOmega n = n * 1 := by rw [mul_one]; exact h.symm
      exact Nat.eq_of_mul_eq_mul_left hpos this
    exact bigOmega_eq_one_iff.mp h1
  · intro hp
    rw [hrad, bigOmega_eq_one_iff.mpr hp, mul_one]

/-! ## §3  Il confine powerful (Teorema 1) -/

lemma sq_lt_two_pow : ∀ m : ℕ, 5 ≤ m → m * m < 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith [ih, hk]

lemma powerful_small {n : ℕ} (hn : 0 < n) (hn16 : n ≤ 16) (hpow : Powerful n)
    (h : n = rad n * bigOmega n) : n = 4 := by
  by_cases hp : n.Prime
  · exfalso
    have h1 := Nat.le_of_dvd hn (hpow n hp dvd_rfl)
    nlinarith [hp.two_le]
  · interval_cases n
    all_goals first
      | rfl
      | (exfalso; apply hp; norm_num; done)
      | (exfalso; revert h; native_decide)

/-- Teorema 1: 4 e' l'unico powerful in A396594. -/
theorem powerful_only_four {n : ℕ} (hn : 0 < n) (hpow : Powerful n)
    (h : n = rad n * bigOmega n) : n = 4 := by
  have hn0 : n ≠ 0 := hn.ne'
  have hK : n / rad n = bigOmega n := kernel_eq h
  have hΩpos : 0 < bigOmega n := pos_of_resonant hn0 h
  -- rad | Ω
  have hrd : rad n ∣ bigOmega n := by
    apply Finset.prod_primes_dvd (bigOmega n)
    · intro a ha; exact (Nat.prime_of_mem_primeFactors ha).prime
    · intro a ha
      have hp := Nat.prime_of_mem_primeFactors ha
      have hsq := hpow a hp (Nat.dvd_of_mem_primeFactors ha)
      have := pow_pred_dvd_kernel hp hn0 (by norm_num : 1 ≤ 2) hsq
      rw [hK] at this
      simpa using this
  have hrle : rad n ≤ bigOmega n := Nat.le_of_dvd hΩpos hrd
  -- 2^Ω ≤ n
  have hpowle : 2 ^ bigOmega n ≤ n := by
    have := List.pow_length_le_prod n.primeFactorsList 2
      (fun x hx => (Nat.prime_of_mem_primeFactorsList hx).two_le)
    rw [Nat.prod_primeFactorsList hn0] at this
    exact this
  have hle : n ≤ bigOmega n * bigOmega n := by
    calc n = rad n * bigOmega n := h
      _ ≤ bigOmega n * bigOmega n := Nat.mul_le_mul_right _ hrle
  have h4 : bigOmega n ≤ 4 := by
    by_contra hc
    have hc' : 5 ≤ bigOmega n := by omega
    have := sq_lt_two_pow (bigOmega n) hc'
    exact lt_irrefl n (lt_of_le_of_lt hle (lt_of_lt_of_le this hpowle))
  have hn16 : n ≤ 16 := by
    calc n ≤ bigOmega n * bigOmega n := hle
      _ ≤ 4 * 4 := Nat.mul_le_mul h4 h4
  exact powerful_small hn hn16 hpow h

/-- Corollario 1: i termini compositi ≠ 4 sono squaremid. -/
theorem corollary_squaremid {n : ℕ} (hn : 1 < n) (h : n = rad n * bigOmega n)
    (hnp : ¬ n.Prime) (h4 : n ≠ 4) : Squaremid n := by
  refine ⟨by omega, ?_, ?_⟩
  · intro hsq
    exact hnp ((squarefree_boundary hsq hn).mp h)
  · intro hpow
    exact h4 (powerful_only_four (by omega) hpow h)

/-! ## §4  Disgiunzione dei blocchi (Teorema 3) -/

lemma omega_eq_imp_squarefree {n : ℕ} (hn : n ≠ 0) (h : smallOmega n = bigOmega n) :
    Squarefree n := by
  rw [Nat.squarefree_iff_nodup_primeFactorsList hn]
  have hcard : n.primeFactors.card = n.primeFactorsList.dedup.length :=
    List.card_toFinset _
  have h1 : n.primeFactorsList.dedup.length = n.primeFactorsList.length := by
    rw [← hcard]; exact h
  have hs := List.dedup_sublist n.primeFactorsList
  have e : n.primeFactorsList.dedup = n.primeFactorsList := by
    exact hs.eq_of_length h1
  have := List.nodup_dedup n.primeFactorsList
  rwa [e] at this

theorem resonant_blocks_disjoint {n : ℕ} (hn : n ≠ 0)
    (h1 : n = rad n * smallOmega n) (h2 : n = rad n * bigOmega n) : Squarefree n := by
  have hr := rad_pos n
  have : smallOmega n = bigOmega n := Nat.eq_of_mul_eq_mul_left hr (h1.symm.trans h2)
  exact omega_eq_imp_squarefree hn this

/-- Teorema 3: V7917 ∩ V7918 = ∅. -/
theorem theorem3 {n : ℕ} (hsm : Squaremid n) :
    ¬ (n = rad n * smallOmega n ∧ n = rad n * bigOmega n) := by
  rintro ⟨h1, h2⟩
  exact hsm.2.1 (resonant_blocks_disjoint hsm.1.ne' h1 h2)

/-! ## §5  Teoremi 4–6 -/

/-- Teorema 4: il massimo fattore primo di k in V7917 ha molteplicita' 1. -/
theorem theorem4 {n p : ℕ} (hn : n ≠ 0) (hres : n = rad n * smallOmega n)
    (hp : p.Prime) (hmax : ∀ q ∈ n.primeFactors, q ≤ p) :
    ¬ p ^ 2 ∣ n := by
  intro hsq
  have hK : n / rad n = smallOmega n := kernel_eq hres
  have hd : p ∣ smallOmega n := by
    have := pow_pred_dvd_kernel hp hn (by norm_num : 1 ≤ 2) hsq
    rw [hK] at this
    simpa using this
  have hpos : 0 < smallOmega n := pos_of_resonant hn hres
  have hle : p ≤ smallOmega n := Nat.le_of_dvd hpos hd
  have hsub : n.primeFactors ⊆ Finset.Icc 2 p := fun q hq =>
    Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hq).two_le, hmax q hq⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have h2 := hp.two_le
  unfold smallOmega at hle hpos
  omega

/-- Teorema 5 (forma intera): 2^(a_p - 1) ≤ B, equivalente a a_p ≤ 1 + log₂ B. -/
theorem theorem5 {n p a B f : ℕ} (hn : n ≠ 0) (hres : n = rad n * f) (hf : f ≤ B)
    (hp : p.Prime) (ha : 1 ≤ a) (hpa : p ^ a ∣ n) : 2 ^ (a - 1) ≤ B := by
  have hd : p ^ (a - 1) ∣ f := by
    have := pow_pred_dvd_kernel hp hn ha hpa
    rwa [kernel_eq hres] at this
  have hfpos := pos_of_resonant hn hres
  calc 2 ^ (a - 1) ≤ p ^ (a - 1) := Nat.pow_le_pow_left hp.two_le _
    _ ≤ f := Nat.le_of_dvd hfpos hd
    _ ≤ B := hf

/-- Teorema 6: un primo p > B (≥ f(k)) e' "nudo". -/
theorem theorem6 {n p B f : ℕ} (hn : n ≠ 0) (hres : n = rad n * f) (hf : f ≤ B)
    (hp : p.Prime) (hB : B < p) : ¬ p ^ 2 ∣ n := by
  intro hsq
  have hd : p ∣ f := by
    have := pow_pred_dvd_kernel hp hn (by norm_num : 1 ≤ 2) hsq
    rw [kernel_eq hres] at this
    simpa using this
  have hfpos := pos_of_resonant hn hres
  have := Nat.le_of_dvd hfpos hd
  omega

/-! ## §6  Teorema 7 (rigidita' con ω(k) primo) -/

theorem theorem7 {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime)
    (hres : n = rad n * smallOmega n) (hω : smallOmega n = q) :
    q ^ 2 ∣ n ∧ ¬ q ^ 3 ∣ n ∧ ∀ r, r.Prime → r ∣ n → (r ^ 2 ∣ n ↔ r = q) := by
  have hK : n / rad n = q := (kernel_eq hres).trans hω
  have h1 : q ^ 2 ∣ n := dvd_kernel_imp_sq hq hn (by rw [hK])
  refine ⟨h1, ?_, ?_⟩
  · intro h
    have := pow_pred_dvd_kernel hq hn (by norm_num : 1 ≤ 3) h
    rw [hK, show 3 - 1 = 2 from rfl] at this
    have hle := Nat.le_of_dvd hq.pos this
    nlinarith [hq.two_le]
  · intro r hr _
    constructor
    · intro h2
      have := pow_pred_dvd_kernel hr hn (by norm_num : 1 ≤ 2) h2
      rw [hK] at this
      have hd : r ∣ q := by simpa using this
      exact (Nat.prime_dvd_prime_iff_eq hr hq).mp hd
    · intro h
      rw [h]; exact h1

/-! ## Controlli numerici limitati (native_decide) -/

/-- Esempi della tabella §2.2 e della tabella primoriale. -/
example : 1050 = rad 1050 * bigOmega 1050 := by native_decide
example : 1260 = rad 1260 * bigOmega 1260 := by native_decide
example : 1650 = rad 1650 * bigOmega 1650 := by native_decide
example : 1980 = rad 1980 * bigOmega 1980 := by native_decide
example : 18480 = rad 18480 * bigOmega 18480 := by native_decide
example : 210210 = rad 210210 * bigOmega 210210 := by native_decide
example : 4594590 = rad 4594590 * bigOmega 4594590 := by native_decide
example : 96469595752530 = rad 96469595752530 * bigOmega 96469595752530 := by native_decide

/-- Famiglie 9p e 8p, per p < 200. -/
example : ∀ p ∈ Finset.range 200, p.Prime → p ≠ 3 →
    9 * p = rad (9 * p) * bigOmega (9 * p) := by native_decide
example : ∀ p ∈ Finset.range 200, p.Prime → p ≠ 2 →
    8 * p = rad (8 * p) * bigOmega (8 * p) := by native_decide

/-- Sotto 1050 ogni composto di A396594 e' 4, 8p o 9p (1050 e' il primo "non conforme"). -/
example : ∀ n ∈ Finset.Icc 2 1049, (n = rad n * bigOmega n ∧ ¬ n.Prime) →
    n = 4 ∨ ∃ p ∈ Finset.range 1050, p.Prime ∧ (n = 8 * p ∨ n = 9 * p) := by
  native_decide

/-- Primi termini di A397499 (V7917). -/
example : ∀ n ∈ [12, 20, 28, 44, 52, 68, 76, 90, 92, 116, 124, 126, 148, 164, 172, 188,
    198, 212], n = rad n * smallOmega n := by native_decide

/-- Primi termini di A397500 (V7918). -/
example : ∀ n ∈ [18, 24, 40, 45, 56, 63, 88, 99, 104, 117, 136, 152, 153, 171, 184, 207,
    232, 248], n = rad n * bigOmega n := by native_decide

/-- 315 = 3²·5·7 (esempio del Teorema 7). -/
example : 315 = rad 315 * smallOmega 315 := by native_decide
