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

/-! ## §5.0  Teoremi 8–9 (classificazione ψ di Dedekind e φ di Euler)

NOTA: questa sezione e' un *tentativo*, corretto rispetto agli errori del primo giro di
compilazione esterna. Non ho ancora una conferma di compilazione pulita: se emergono altri
errori, mandameli e la correggo di nuovo. Per ridurre il rischio ho evitato del tutto
`Nat.factorization_prod_pow_eq_self` (firma incerta) e `Nat.factorization_prime_pow`
(non esiste con quel nome): φ e ψ sono ora definiti *direttamente* come
`(n / rad n) * ∏(p∓1)`, che e' esattamente l'identita' algebrica usata nella dimostrazione
cartacea (φ(n) = n·∏(1-1/p) = (n/rad n)·∏(p-1), e analogamente per ψ), cosi' l'identita'
e' vera per definizione e non richiede piu' nessun lemma di fattorizzazione globale.
-/

/-- Prodotto dei fattori (p + 1) sui primi distinti di n. -/
def succProd (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (p + 1)

/-- Prodotto dei fattori (p - 1) sui primi distinti di n. -/
def predProd (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (p - 1)

/-- ψ di Dedekind (A001615): ψ(n) = n · ∏_{p|n} (1 + 1/p) = (n/rad n) · ∏_{p|n} (p+1). -/
def dedekindPsi (n : ℕ) : ℕ := (n / rad n) * succProd n

/-- φ di Euler (A000010): φ(n) = n · ∏_{p|n} (1 - 1/p) = (n/rad n) · ∏_{p|n} (p-1). -/
def eulerPhi (n : ℕ) : ℕ := (n / rad n) * predProd n

/-- Teorema 8: nessun n > 1 e' ψ-resonant (l'insieme ψ-resonant e' vuoto). -/
theorem theorem8_psi_resonant_empty {n : ℕ} (hn : 1 < n) :
    n ≠ rad n * dedekindPsi n := by
  intro h
  have hn0 : n ≠ 0 := by omega
  have hK : n / rad n = dedekindPsi n := kernel_eq h
  have hEq : n / rad n = (n / rad n) * succProd n := hK
  have hposf : 0 < dedekindPsi n := pos_of_resonant hn0 h
  have hpos : 0 < n / rad n := by rw [hK]; exact hposf
  have hone : (n / rad n) * 1 = (n / rad n) * succProd n := by rw [mul_one]; exact hEq
  have hsucc1 : succProd n = 1 := (Nat.eq_of_mul_eq_mul_left hpos hone).symm
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hn0⟩
  have hsplit : succProd n = (p + 1) * ∏ q ∈ n.primeFactors.erase p, (q + 1) :=
    (Finset.mul_prod_erase n.primeFactors (fun q => q + 1) hpmem).symm
  have hge3 : 3 ≤ p + 1 := by have := hp.two_le; omega
  have hrest_pos : 1 ≤ ∏ q ∈ n.primeFactors.erase p, (q + 1) :=
    Finset.one_le_prod (fun q _ => by omega)
  have h3le : 3 ≤ succProd n := by
    rw [hsplit]
    calc 3 = 3 * 1 := by ring
      _ ≤ (p + 1) * ∏ q ∈ n.primeFactors.erase p, (q + 1) :=
        Nat.mul_le_mul hge3 hrest_pos
  omega

/-- Se tutti i fattori primi di m sono uguali a 2, m e' una potenza di 2.
    Dimostrato per induzione forte, senza passare da `Nat.factorization`. -/
lemma eq_pow_two_of_primeFactors_eq_two :
    ∀ m : ℕ, m ≠ 0 → (∀ p ∈ m.primeFactors, p = 2) → ∃ a, m = 2 ^ a := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm0 hall
    by_cases hm1 : m = 1
    · exact ⟨0, by simp [hm1]⟩
    · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hm1
      have hp2 : p = 2 := hall p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hm0⟩)
      subst hp2
      obtain ⟨k, hk⟩ := hpdvd
      have hk0 : k ≠ 0 := fun hk0 => hm0 (by rw [hk, hk0, mul_zero])
      have hklt : k < m := by
        have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        omega
      have hkall : ∀ q ∈ k.primeFactors, q = 2 := by
        intro q hq
        apply hall
        have hqdvd : q ∣ m := by
          rw [hk]
          exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) 2
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hqdvd, hm0⟩
      obtain ⟨a, ha⟩ := ih k hklt hk0 hkall
      refine ⟨a + 1, ?_⟩
      rw [hk, ha, pow_succ]
      ring

/-- Teorema 9: il φ-resonant integer n > 0 e' esattamente una potenza di 2 (A000079). -/
theorem theorem9_phi_resonant_iff_pow_two {n : ℕ} (hn : n ≠ 0) :
    n = rad n * eulerPhi n ↔ ∃ a, n = 2 ^ a := by
  constructor
  · intro h
    have hK : n / rad n = eulerPhi n := kernel_eq h
    have hEq : n / rad n = (n / rad n) * predProd n := hK
    have hposf : 0 < eulerPhi n := pos_of_resonant hn h
    have hpos : 0 < n / rad n := by rw [hK]; exact hposf
    have hone : (n / rad n) * 1 = (n / rad n) * predProd n := by rw [mul_one]; exact hEq
    have hpred1 : predProd n = 1 := (Nat.eq_of_mul_eq_mul_left hpos hone).symm
    have hall2 : ∀ p ∈ n.primeFactors, p = 2 := by
      intro p hp
      by_contra hne
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hge3 : 3 ≤ p := by have := hprime.two_le; omega
      have hge2 : 2 ≤ p - 1 := by omega
      have hsplit : predProd n = (p - 1) * ∏ q ∈ n.primeFactors.erase p, (q - 1) :=
        (Finset.mul_prod_erase n.primeFactors (fun q => q - 1) hp).symm
      have hrest_pos : 1 ≤ ∏ q ∈ n.primeFactors.erase p, (q - 1) :=
        Finset.one_le_prod (fun q hq => by
          have := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).two_le
          omega)
      have h2le : 2 ≤ predProd n := by
        rw [hsplit]
        calc 2 = 2 * 1 := by ring
          _ ≤ (p - 1) * ∏ q ∈ n.primeFactors.erase p, (q - 1) :=
            Nat.mul_le_mul hge2 hrest_pos
      omega
    exact eq_pow_two_of_primeFactors_eq_two n hn hall2
  · rintro ⟨a, rfl⟩
    rcases Nat.eq_zero_or_pos a with ha0 | hapos
    · subst ha0; native_decide
    · have hpf : (2 ^ a : ℕ).primeFactors = {2} :=
        Nat.primeFactors_prime_pow (by omega) Nat.prime_two
      have hrad : rad (2 ^ a) = 2 := by
        show (∏ p ∈ (2 ^ a : ℕ).primeFactors, p) = 2
        rw [hpf]; simp
      have hpredProd : predProd (2 ^ a) = 1 := by
        show (∏ p ∈ (2 ^ a : ℕ).primeFactors, (p - 1)) = 1
        rw [hpf]; simp
      have hphi : eulerPhi (2 ^ a) = 2 ^ (a - 1) := by
        show (2 ^ a / rad (2 ^ a)) * predProd (2 ^ a) = 2 ^ (a - 1)
        rw [hrad, hpredProd, mul_one]
        have hpow : (2 : ℕ) ^ a = 2 ^ (a - 1) * 2 := by
          rw [← pow_succ]
          congr 1
          omega
        rw [hpow, Nat.mul_div_cancel _ (by norm_num : 0 < 2)]
      rw [hrad, hphi]
      have hpow2 : (2 : ℕ) ^ a = 2 * 2 ^ (a - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      exact hpow2

/-! ## §5.0 Teorema 10 -/

/-- Numero di divisori d(n) (A000005), definito direttamente dalla fattorizzazione canonica. -/
def numDivisors (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (n.factorization p + 1)

/-! ## Controlli numerici limitati (native_decide) -/

/-- Teorema 10, verificato per terne esplicite di primi dispari distinti. -/
example : (2 ^ 7 * 3 * 5 * 7) = rad (2 ^ 7 * 3 * 5 * 7) * numDivisors (2 ^ 7 * 3 * 5 * 7) := by
  native_decide
example : (2 ^ 7 * 3 * 5 * 11) = rad (2 ^ 7 * 3 * 5 * 11) * numDivisors (2 ^ 7 * 3 * 5 * 11) := by
  native_decide
example : (2 ^ 7 * 5 * 7 * 11) = rad (2 ^ 7 * 5 * 7 * 11) * numDivisors (2 ^ 7 * 5 * 7 * 11) := by
  native_decide
example : (2 ^ 7 * 11 * 13 * 17) = rad (2 ^ 7 * 11 * 13 * 17) * numDivisors (2 ^ 7 * 11 * 13 * 17) := by
  native_decide
/-- Terne esplicite valide fino a 50, scelte tra i primi dispari sotto 50. -/
example : ∀ a ∈ ({3,5,7,11,13,17,19,23,29,31,37,41,43,47} : Finset ℕ),
    ∀ b ∈ ({3,5,7,11,13,17,19,23,29,31,37,41,43,47} : Finset ℕ),
    ∀ c ∈ ({3,5,7,11,13,17,19,23,29,31,37,41,43,47} : Finset ℕ),
    a.Prime → b.Prime → c.Prime → a < b → b < c →
    (2 ^ 7 * a * b * c) = rad (2 ^ 7 * a * b * c) * numDivisors (2 ^ 7 * a * b * c) := by
  native_decide

/-- Blocchi autonomi (8 = 2^3, 9 = 3^2) e il loro prodotto 72. -/
example : (8 : ℕ) = rad 8 * numDivisors 8 := by native_decide
example : (9 : ℕ) = rad 9 * numDivisors 9 := by native_decide
example : (72 : ℕ) = rad 72 * numDivisors 72 := by native_decide

/-- Composability: famiglia t=3 moltiplicata per il blocco 9 (famiglia B del testo). -/
example : (2 ^ 7 * 3 ^ 2 * 5 * 7 * 11) =
    rad (2 ^ 7 * 3 ^ 2 * 5 * 7 * 11) * numDivisors (2 ^ 7 * 3 ^ 2 * 5 * 7 * 11) := by
  native_decide
example : (2 ^ 7 * 3 ^ 2 * 5 * 7 * 13) =
    rad (2 ^ 7 * 3 ^ 2 * 5 * 7 * 13) * numDivisors (2 ^ 7 * 3 ^ 2 * 5 * 7 * 13) := by
  native_decide

/-- Esempi della tabella §2.2 e della tabella primoriale. -/
example : 1050 = rad 1050 * bigOmega 1050 := by native_decide
example : 1260 = rad 1260 * bigOmega 1260 := by native_decide
example : 1650 = rad 1650 * bigOmega 1650 := by native_decide
example : 1980 = rad 1980 * bigOmega 1980 := by native_decide
example : 18480 = rad 18480 * bigOmega 18480 := by native_decide
example : 210210 = rad 210210 * bigOmega 210210 := by native_decide
example : 4594590 = rad 4594590 * bigOmega 4594590 := by native_decide
example : 96469595752530 = rad 96469595752530 * bigOmega 96469595752530 := by native_decide

/-- Teorema 11: famiglia 4p per V7917 (ω-resonant), p primo dispari < 200. -/
example : ∀ p ∈ Finset.range 200, p.Prime → p ≠ 2 →
    4 * p = rad (4 * p) * smallOmega (4 * p) := by native_decide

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

/-- Controlli numerici su definizioni e teoremi 8–9: nessuna soluzione ψ-resonant
    sotto 50, e le soluzioni φ-resonant sotto 50 sono esattamente le potenze di 2. -/
example : ∀ n ∈ Finset.Icc 2 50, n ≠ rad n * dedekindPsi n := by native_decide
example : ∀ n ∈ Finset.Icc 1 50, n = rad n * eulerPhi n ↔
    n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 ∨ n = 32 := by native_decide

/-! ## §5.0  Teoremi 10 e 11, in forma generale (non solo native_decide) -/

lemma primeFactors_disjoint_of_coprime {n r : ℕ} (hcop : Nat.Coprime n r) :
    Disjoint n.primeFactors r.primeFactors := by
  rw [Finset.disjoint_left]
  intro p hpn hpr
  have hpdn : p ∣ n := Nat.dvd_of_mem_primeFactors hpn
  have hpdr : p ∣ r := Nat.dvd_of_mem_primeFactors hpr
  have hp := Nat.prime_of_mem_primeFactors hpn
  have hdg : p ∣ Nat.gcd n r := Nat.dvd_gcd hpdn hpdr
  rw [hcop] at hdg
  exact hp.ne_one (Nat.dvd_one.mp hdg)

lemma rad_mul_coprime {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hcop : Nat.Coprime n r) :
    rad (n * r) = rad n * rad r := by
  unfold rad
  rw [Nat.primeFactors_mul hn hr]
  exact Finset.prod_union (primeFactors_disjoint_of_coprime hcop)

lemma numDivisors_mul_coprime {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hcop : Nat.Coprime n r) :
    numDivisors (n * r) = numDivisors n * numDivisors r := by
  unfold numDivisors
  have hdisj := primeFactors_disjoint_of_coprime hcop
  rw [Nat.primeFactors_mul hn hr, Finset.prod_union hdisj]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    have hrp : r.factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdvd
      have hpr : p ∈ r.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdvd, hr⟩
      exact (Finset.disjoint_left.mp hdisj) hp hpr
    rw [Nat.factorization_mul hn hr]
    simp [hrp]
  · apply Finset.prod_congr rfl
    intro p hp
    have hnp : n.factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdvd
      have hpn : p ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdvd, hn⟩
      exact (Finset.disjoint_left.mp hdisj) hpn hp
    rw [Nat.factorization_mul hn hr]
    simp [hnp]

/-- Teorema 11 (composability), in generale: il prodotto di due d-resonant coprimi
    e' ancora d-resonant. -/
theorem theorem11_composability {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hcop : Nat.Coprime n r)
    (hresn : n = rad n * numDivisors n) (hresr : r = rad r * numDivisors r) :
    n * r = rad (n * r) * numDivisors (n * r) := by
  rw [rad_mul_coprime hn hr hcop, numDivisors_mul_coprime hn hr hcop]
  calc n * r = (rad n * numDivisors n) * (rad r * numDivisors r) := by rw [← hresn, ← hresr]
    _ = (rad n * rad r) * (numDivisors n * numDivisors r) := by ring

lemma rad_prime_pow {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) : rad (p ^ a) = p := by
  unfold rad
  rw [Nat.primeFactors_prime_pow ha hp]
  simp

lemma numDivisors_prime_pow {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) :
    numDivisors (p ^ a) = a + 1 := by
  unfold numDivisors
  rw [Nat.primeFactors_prime_pow ha hp]
  have hfact : (p ^ a).factorization p = a := by
    rw [Nat.factorization_pow]
    simp [Nat.Prime.factorization_self hp]
  rw [Finset.prod_singleton, hfact]

lemma rad_prime {q : ℕ} (hq : q.Prime) : rad q = q := by
  simpa using rad_prime_pow hq (one_ne_zero)

lemma numDivisors_prime {q : ℕ} (hq : q.Prime) : numDivisors q = 2 := by
  simpa using numDivisors_prime_pow hq (one_ne_zero)

/-- rad e numDivisors di un prodotto di primi distinti. -/
lemma rad_and_numDivisors_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    rad (∏ q ∈ S, q) = ∏ q ∈ S, q ∧ numDivisors (∏ q ∈ S, q) = 2 ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rad, numDivisors]
  | @insert q S' hqS' ih =>
    have hq : q.Prime := hS q (Finset.mem_insert_self q S')
    have hS' : ∀ x ∈ S', x.Prime := fun x hx => hS x (Finset.mem_insert_of_mem hx)
    obtain ⟨ihrad, ihnum⟩ := ih hS'
    have hprodne : (∏ x ∈ S', x) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x hx => (hS' x hx).pos.ne'
    have hqcop : Nat.Coprime q (∏ x ∈ S', x) := by
      rw [hq.coprime_iff_not_dvd]
      intro hdvd
      have hex : ∃ x ∈ S', q ∣ x := hq.prime.exists_mem_finset_dvd hdvd
      obtain ⟨x, hx, hqx⟩ := hex
      have hxp : x.Prime := hS' x hx
      have : q = x := (Nat.prime_dvd_prime_iff_eq hq hxp).mp hqx
      exact hqS' (this ▸ hx)
    have hcardins : (insert q S').card = S'.card + 1 := by
      rw [Finset.card_insert_eq_ite]; simp [hqS']
    rw [Finset.prod_insert hqS', hcardins]
    have hqne : q ≠ 0 := hq.pos.ne'
    constructor
    · rw [rad_mul_coprime hqne hprodne hqcop, rad_prime hq, ihrad]
    · rw [numDivisors_mul_coprime hqne hprodne hqcop, numDivisors_prime hq, ihnum, pow_succ]
      ring

/-- Teorema 10, in forma generale: per ogni primo p, esponente a ≥ 1, e insieme S di m
    primi distinti ≠ p, se p^(a-1) = (a+1)·2^m allora n = p^a · ∏_{q∈S} q e' d-resonant. -/
theorem theorem10_general {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime) (hSne : p ∉ S) (heq : p ^ (a - 1) = (a + 1) * 2 ^ S.card) :
    (p ^ a * ∏ q ∈ S, q) = rad (p ^ a * ∏ q ∈ S, q) * numDivisors (p ^ a * ∏ q ∈ S, q) := by
  have hprodne : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hS q hq).pos.ne'
  have hpane : p ^ a ≠ 0 := pow_ne_zero a hp.pos.ne'
  have hcop : Nat.Coprime (p ^ a) (∏ q ∈ S, q) := by
    have hpM : Nat.Coprime p (∏ q ∈ S, q) := by
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      have hex : ∃ q ∈ S, p ∣ q := hp.prime.exists_mem_finset_dvd hdvd
      obtain ⟨q, hq, hpq⟩ := hex
      have hqp : q.Prime := hS q hq
      exact hSne (((Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq) ▸ hq)
    exact hpM.pow_left a
  obtain ⟨hradS, hnumS⟩ := rad_and_numDivisors_prod_primes hS
  rw [rad_mul_coprime hpane hprodne hcop, numDivisors_mul_coprime hpane hprodne hcop,
      rad_prime_pow hp ha, numDivisors_prime_pow hp ha, hradS, hnumS]
  have hpow : p ^ a = p ^ (a - 1) * p := by
    rw [← pow_succ]; congr 1; omega
  rw [hpow, heq]
  ring

lemma two_pow_ge_add_two {t : ℕ} (ht : 2 ≤ t) : t + 2 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

/-- Corollario: la famiglia F_t del testo (t ≥ 2), con a = 2^t - 1 e m = 2^t - t - 2. -/
theorem theorem10_Ft_family {t : ℕ} (ht : 2 ≤ t) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime) (hSne : 2 ∉ S) (hcard : S.card = 2 ^ t - t - 2) :
    (2 ^ (2 ^ t - 1) * ∏ q ∈ S, q) =
      rad (2 ^ (2 ^ t - 1) * ∏ q ∈ S, q) * numDivisors (2 ^ (2 ^ t - 1) * ∏ q ∈ S, q) := by
  have h4le : 4 ≤ 2 ^ t := by
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  have ha_ne : 2 ^ t - 1 ≠ 0 := by omega
  apply theorem10_general Nat.prime_two ha_ne S hS hSne
  have h2t1 : 1 ≤ 2 ^ t := by omega
  have hta : 2 ^ t - 1 - 1 = 2 ^ t - 2 := by omega
  have htb : 2 ^ t - 1 + 1 = 2 ^ t := by omega
  rw [hta, hcard, htb]
  have ht2 : t + 2 ≤ 2 ^ t := two_pow_ge_add_two ht
  have hsplit : 2 ^ t - 2 = t + (2 ^ t - t - 2) := by omega
  rw [hsplit, pow_add]

/-! ## §5.0  Teorema 14 (structure theorem: core powerful arbitrario) -/

/-- Generalizzazione di `rad_and_numDivisors_prod_primes` a potenze di primi
    arbitrarie: per un insieme finito T di primi distinti, ciascuno con
    esponente `a p ≥ 1`, rad e numDivisors del prodotto delle potenze
    sono quelli attesi. -/
lemma rad_and_numDivisors_prod_prime_powers {T : Finset ℕ} (a : ℕ → ℕ)
    (hT : ∀ p ∈ T, p.Prime) (ha : ∀ p ∈ T, 1 ≤ a p) :
    rad (∏ p ∈ T, p ^ a p) = ∏ p ∈ T, p ∧
    numDivisors (∏ p ∈ T, p ^ a p) = ∏ p ∈ T, (a p + 1) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [rad, numDivisors]
  | @insert p T' hpT' ih =>
    have hp : p.Prime := hT p (Finset.mem_insert_self p T')
    have hT' : ∀ x ∈ T', x.Prime := fun x hx => hT x (Finset.mem_insert_of_mem hx)
    have ha' : ∀ x ∈ T', 1 ≤ a x := fun x hx => ha x (Finset.mem_insert_of_mem hx)
    obtain ⟨ihrad, ihnum⟩ := ih hT' ha'
    have hap : 1 ≤ a p := ha p (Finset.mem_insert_self p T')
    have hane : a p ≠ 0 := by omega
    have hprodne : (∏ x ∈ T', x ^ a x) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x hx => pow_ne_zero _ (hT' x hx).pos.ne'
    have hqcop : Nat.Coprime (p ^ a p) (∏ x ∈ T', x ^ a x) := by
      apply Nat.Coprime.pow_left
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      have hex : ∃ x ∈ T', p ∣ x ^ a x := hp.prime.exists_mem_finset_dvd hdvd
      obtain ⟨x, hx, hpx⟩ := hex
      have hxp : x.Prime := hT' x hx
      have hpdvdx : p ∣ x := hp.prime.dvd_of_dvd_pow hpx
      have hpx' : p = x := (Nat.prime_dvd_prime_iff_eq hp hxp).mp hpdvdx
      exact hpT' (hpx' ▸ hx)
    have hpane : p ^ a p ≠ 0 := pow_ne_zero _ hp.pos.ne'
    rw [Finset.prod_insert hpT', Finset.prod_insert hpT']
    constructor
    · rw [rad_mul_coprime hpane hprodne hqcop, rad_prime_pow hp hane, ihrad]
    · rw [numDivisors_mul_coprime hpane hprodne hqcop, numDivisors_prime_pow hp hane, ihnum]

/-- Teorema 14 (structure theorem for $d$-resonant integers): sia $T$ un insieme
    finito di primi distinti con esponenti $a_p \ge 1$ (il core powerful, se ogni
    $a_p \ge 2$, ma qui basta $\ge 1$) e $S$ un insieme finito di primi disgiunto da
    $T$ (la parte squarefree coprimaria). Allora
    $n = \prod_{p\in T} p^{a_p} \cdot \prod_{q\in S} q$ è $d$-resonant se e solo se
    $\prod_{p\in T} p^{a_p} = \big(\prod_{p\in T} p\big) \big(\prod_{p\in T}(a_p+1)\big) 2^{|S|}$,
    cioè se e solo se $\prod_{p\in T} p^{a_p-1} = \big(\prod_{p\in T}(a_p+1)\big) 2^{|S|}$.
    Questo generalizza il Teorema 10 (caso $|T|=1$) a un core con più primi, e
    riduce interamente la classificazione dei $d$-resonant integers alla
    classificazione dei core $\prod p^{a_p}$ per cui il rapporto
    $\prod p^{a_p-1}/(a_p+1)$ è una potenza di $2$. -/
theorem theorem14_structure {T S : Finset ℕ} (a : ℕ → ℕ)
    (hT : ∀ p ∈ T, p.Prime) (ha : ∀ p ∈ T, 1 ≤ a p)
    (hS : ∀ q ∈ S, q.Prime) (hdisj : Disjoint T S) :
    (∏ p ∈ T, p ^ a p) * (∏ q ∈ S, q) =
      rad ((∏ p ∈ T, p ^ a p) * (∏ q ∈ S, q)) *
        numDivisors ((∏ p ∈ T, p ^ a p) * (∏ q ∈ S, q)) ↔
    ∏ p ∈ T, p ^ a p = (∏ p ∈ T, p) * (∏ p ∈ T, (a p + 1)) * 2 ^ S.card := by
  classical
  set C := ∏ p ∈ T, p ^ a p with hCdef
  set s := ∏ q ∈ S, q with hsdef
  have hCne : C ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hT p hp).pos.ne'
  have hsne : s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hS q hq).pos.ne'
  have hspos : 0 < s := Nat.pos_of_ne_zero hsne
  have hcop : Nat.Coprime C s := by
    by_contra hcontra
    have hgcdpos : 0 < Nat.gcd C s := Nat.gcd_pos_of_pos_left s (Nat.pos_of_ne_zero hCne)
    have hgcdne1 : Nat.gcd C s ≠ 1 := hcontra
    have hgcd2 : 2 ≤ Nat.gcd C s := by omega
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd C s ≠ 1)
    have hpC : p ∣ C := hpdvd.trans (Nat.gcd_dvd_left C s)
    have hps : p ∣ s := hpdvd.trans (Nat.gcd_dvd_right C s)
    have hpT : p ∈ T := by
      rw [hCdef] at hpC
      have hex : ∃ x ∈ T, p ∣ x ^ a x := hp.prime.exists_mem_finset_dvd hpC
      obtain ⟨x, hx, hpx⟩ := hex
      have hxp : x.Prime := hT x hx
      have hpdvdx : p ∣ x := hp.prime.dvd_of_dvd_pow hpx
      have : p = x := (Nat.prime_dvd_prime_iff_eq hp hxp).mp hpdvdx
      exact this ▸ hx
    have hpS : p ∈ S := by
      rw [hsdef] at hps
      have hex : ∃ x ∈ S, p ∣ x := hp.prime.exists_mem_finset_dvd hps
      obtain ⟨x, hx, hpx⟩ := hex
      have hxp : x.Prime := hS x hx
      have : p = x := (Nat.prime_dvd_prime_iff_eq hp hxp).mp hpx
      exact this ▸ hx
    exact (Finset.disjoint_left.mp hdisj) hpT hpS
  obtain ⟨hradC, hnumC⟩ := rad_and_numDivisors_prod_prime_powers a hT ha
  obtain ⟨hradS, hnumS⟩ := rad_and_numDivisors_prod_primes hS
  show C * s = rad (C * s) * numDivisors (C * s) ↔ _
  rw [rad_mul_coprime hCne hsne hcop, numDivisors_mul_coprime hCne hsne hcop,
      hradC, hnumC, hradS, hnumS]
  constructor
  · intro h
    have h2 : C * s = ((∏ p ∈ T, p) * (∏ p ∈ T, (a p + 1)) * 2 ^ S.card) * s := by
      rw [h]; ring
    exact Nat.eq_of_mul_eq_mul_right hspos h2
  · intro h
    rw [h]; ring

/-- Teorema 10 come caso particolare del Teorema 14 (|T| = 1). -/
example {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime) (hSne : p ∉ S) (heq : p ^ (a - 1) = (a + 1) * 2 ^ S.card) :
    (p ^ a * ∏ q ∈ S, q) = rad (p ^ a * ∏ q ∈ S, q) * numDivisors (p ^ a * ∏ q ∈ S, q) := by
  have ha1 : 1 ≤ a := by omega
  have hdisj : Disjoint ({p} : Finset ℕ) S := by
    rw [Finset.disjoint_left]
    intro x hx hxS
    simp only [Finset.mem_singleton] at hx
    exact hSne (hx ▸ hxS)
  have := (theorem14_structure (fun _ => a) (T := {p}) (S := S)
    (by intro q hq; simp only [Finset.mem_singleton] at hq; rwa [hq])
    (by intro q hq; simp only [Finset.mem_singleton] at hq; rwa [hq])
    hS hdisj).mpr (by
      simp only [Finset.prod_singleton, Finset.card_singleton]
      have hpow : p ^ a = p ^ (a - 1) * p := by rw [← pow_succ]; congr 1; omega
      rw [hpow, heq]; ring)
  simpa only [Finset.prod_singleton] using this

/-! ## §8  Verifica dell'idea: risonanza vs. soglia di Kurlberg–Lagarias–Pomerance

Kurlberg–Lagarias–Pomerance (densità degli insiemi product-free) mostrano che la densità
`D(n)` di certi insiemi product-free è `< 1/2` non appena `ω(n/rad(n)) ≤ 5`, e che gli `n`
con `ω(n/rad(n)) ≥ 6` hanno densità ≈ `1.56e-8`. L'idea da testare: la condizione di
risonanza vincola `n/rad(n)`, quindi ci si può chiedere se può mai forzare
`ω(n/rad(n)) ≥ 6`. Per ogni `n` prodotto come nel Teorema 14 (core su `T`, parte
squarefree su `S` disgiunta), il kernel `n/rad(n)` è esattamente `∏_{p∈T} p^(a_p - 1)`,
i cui fattori primi stanno tutti in `T` — quindi `ω(n/rad(n)) ≤ |T|` *indipendentemente*
dagli esponenti o dalla scelta di `S`. La soglia KLP di 6 primi nel kernel non è dunque mai
raggiunta da nessuna delle famiglie di questo paper, il cui core ha sempre `|T| ≤ 2`
primi (un primo singolo per il Teorema 10/famiglie `F_t`, al più due componendo con i
blocchi standalone `8, 9` del Teorema 11): la connessione è reale ma banale per questa
classe, non una scoperta nuova. -/

/-- Il kernel `n/rad(n)` di un `n` costruito come nel Teorema 14 è esattamente il prodotto
    delle potenze decrementate sul core `T`; la parte squarefree `S` si cancella
    interamente. -/
lemma kernel_eq_core_pred {T S : Finset ℕ} (a : ℕ → ℕ)
    (hT : ∀ p ∈ T, p.Prime) (ha : ∀ p ∈ T, 1 ≤ a p)
    (hS : ∀ q ∈ S, q.Prime) (hdisj : Disjoint T S) :
    ((∏ p ∈ T, p ^ a p) * (∏ q ∈ S, q)) /
        rad ((∏ p ∈ T, p ^ a p) * (∏ q ∈ S, q)) = ∏ p ∈ T, p ^ (a p - 1) := by
  classical
  set C := ∏ p ∈ T, p ^ a p with hCdef
  set s := ∏ q ∈ S, q with hsdef
  have hCne : C ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hT p hp).pos.ne'
  have hsne : s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hS q hq).pos.ne'
  have hcop : Nat.Coprime C s := by
    by_contra hcontra
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (hcontra : Nat.gcd C s ≠ 1)
    have hpC : p ∣ C := hpdvd.trans (Nat.gcd_dvd_left C s)
    have hps : p ∣ s := hpdvd.trans (Nat.gcd_dvd_right C s)
    have hpT : p ∈ T := by
      rw [hCdef] at hpC
      obtain ⟨x, hx, hpx⟩ := hp.prime.exists_mem_finset_dvd hpC
      have hxp : x.Prime := hT x hx
      have : p = x := (Nat.prime_dvd_prime_iff_eq hp hxp).mp (hp.prime.dvd_of_dvd_pow hpx)
      exact this ▸ hx
    have hpS : p ∈ S := by
      rw [hsdef] at hps
      obtain ⟨x, hx, hpx⟩ := hp.prime.exists_mem_finset_dvd hps
      have hxp : x.Prime := hS x hx
      have : p = x := (Nat.prime_dvd_prime_iff_eq hp hxp).mp hpx
      exact this ▸ hx
    exact (Finset.disjoint_left.mp hdisj) hpT hpS
  obtain ⟨hradC, _⟩ := rad_and_numDivisors_prod_prime_powers a hT ha
  obtain ⟨hradS, _⟩ := rad_and_numDivisors_prod_primes hS
  rw [rad_mul_coprime hCne hsne hcop, hradC, hradS, hCdef]
  have hCfac : C = (∏ p ∈ T, p ^ (a p - 1)) * (∏ p ∈ T, p) := by
    rw [hCdef, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hap := ha p hp
    rw [← pow_succ]
    congr 1
    omega
  rw [show (∏ p ∈ T, p ^ a p) * s = (∏ p ∈ T, p ^ (a p - 1)) * (∏ p ∈ T, p) * s from
    by rw [← hCfac]]
  rw [mul_assoc, Nat.mul_div_cancel_left _
    (Finset.prod_pos fun p hp => (hT p hp).pos)]

/-- Test formale dell'idea: `ω(n/rad(n)) ≤ |T|` per ogni `n` costruito come nel
    Teorema 14. In particolare, se il core ha al più 5 primi distinti, la soglia
    di Kurlberg–Lagarias–Pomerance `ω(n/rad(n)) ≤ 5` (che implica `D(n) < 1/2`) è
    automaticamente soddisfatta, qualunque sia la parte squarefree `S`. -/
theorem smallOmega_kernel_le_core_card {T S : Finset ℕ} (a : ℕ → ℕ)
    (hT : ∀ p ∈ T, p.Prime) (ha : ∀ p ∈ T, 1 ≤ a p)
    (hS : ∀ q ∈ S, q.Prime) (hdisj : Disjoint T S) :
    smallOmega (((∏ p ∈ T, p ^ a p) * (∏ q ∈ S, q)) /
        rad ((∏ p ∈ T, p ^ a p) * (∏ q ∈ S, q))) ≤ T.card := by
  rw [kernel_eq_core_pred a hT ha hS hdisj]
  unfold smallOmega
  have hsub : (∏ p ∈ T, p ^ (a p - 1)).primeFactors ⊆ T := by
    intro q hq
    have hqne : (∏ p ∈ T, p ^ (a p - 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hT p hp).pos.ne'
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqdvd : q ∣ ∏ p ∈ T, p ^ (a p - 1) := Nat.dvd_of_mem_primeFactors hq
    obtain ⟨x, hx, hqx⟩ := hqp.prime.exists_mem_finset_dvd hqdvd
    have hxp : x.Prime := hT x hx
    have : q = x := (Nat.prime_dvd_prime_iff_eq hqp hxp).mp (hqp.prime.dvd_of_dvd_pow hqx)
    exact this ▸ hx
  exact le_trans (Finset.card_le_card hsub) le_rfl

/-- Verifica numerica su esempi espliciti del paper: il kernel resta sempre con
    `ω(n/rad(n)) ≤ 2`, ben sotto la soglia KLP di 5/6, per 72 (= 8·9, i due blocchi
    standalone) e per un membro di `F_3` composto con il blocco 9. -/
example : smallOmega (72 / rad 72) ≤ 2 := by native_decide
example : smallOmega ((2 ^ 7 * 5 * 7 * 11) / rad (2 ^ 7 * 5 * 7 * 11)) ≤ 2 := by native_decide
example : smallOmega ((9 * (2 ^ 7 * 5 * 7 * 11)) / rad (9 * (2 ^ 7 * 5 * 7 * 11))) ≤ 2 := by
  native_decide
/-- Ω(n)/ω(n/rad(n)) resta lontanissimo dalla soglia di 6 anche sulla famiglia `F_4`
    (il più grande core esplicito del paper, esponente `2^4 - 1 = 15`): il kernel ha
    un solo fattore primo (`2`), qualunque sia il numero di primi dispari liberi. -/
example : smallOmega ((2 ^ 15 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31) /
    rad (2 ^ 15 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31)) = 1 := by native_decide
