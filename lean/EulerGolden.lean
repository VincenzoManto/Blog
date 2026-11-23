import Mathlib

/-!
Verifica formale dei claim di "Symbolic synthesis of Euler Number and the Golden Ratio".
NOTA: scritto senza poter compilare in locale. Se un nome di lemma Mathlib e' cambiato,
correggi l'errore puntuale.
-/

open Filter Topology

/-- §1.1: fattorizzazione di P e Q. -/
theorem P_factor (n : ℝ) : 2 * n - 4 = 2 * (n - 2) := by ring
theorem Q_factor (n : ℝ) : -8 * n ^ 2 + 19 * n - 6 = -((n - 2) * (8 * n - 3)) := by ring

/-- §1.1: la discontinuita' in n = 2 e' rimovibile (P(2) = Q(2) = 0). -/
theorem removable_at_two :
    (2 * (2 : ℝ) - 4 = 0) ∧ (-8 * (2 : ℝ) ^ 2 + 19 * 2 - 6 = 0) := by
  constructor <;> norm_num

/-- §1.1: riduzione della funzione razionale per n ≠ 2. -/
theorem rational_reduction (n : ℝ) (h2 : n ≠ 2) (h3 : 8 * n - 3 ≠ 0) :
    1 + (2 * n - 4) / (-8 * n ^ 2 + 19 * n - 6) = (8 * n - 5) / (8 * n - 3) := by
  have h2' : n - 2 ≠ 0 := sub_ne_zero.mpr h2
  rw [Q_factor]
  have hq : -((n - 2) * (8 * n - 3)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h2' h3)
  have h : (2 * n - 4) / (-((n - 2) * (8 * n - 3))) = -2 / (8 * n - 3) := by
    rw [div_eq_div_iff hq h3]; ring
  rw [h]
  first
    | (field_simp; ring)
    | field_simp

/-- §1.2: cambio di variabile k = 4n - 2. -/
theorem change_of_variable (n k : ℝ) (hk : k = 4 * n - 2) :
    8 * n - 3 = 2 * k + 1 ∧ 8 * n - 5 = 2 * k - 1 := by
  subst hk
  constructor <;> ring

/-- (1 + t/k)^k → exp t. Il nome del lemma Mathlib varia tra versioni: provo piu' varianti. -/
theorem one_plus_div_pow (t : ℝ) :
    Tendsto (fun x : ℕ => (1 + t / (x : ℝ)) ^ x) atTop (𝓝 (Real.exp t)) := by
  exact Real.tendsto_one_add_div_pow_exp t

/-- §1.2: la forma di d'Alembert converge a e. -/
theorem dalembert_limit :
    Tendsto (fun k : ℕ => ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1)) ^ k) atTop
      (𝓝 (Real.exp 1)) := by
  have hA := one_plus_div_pow (1 / 2 : ℝ)
  have hB := one_plus_div_pow (-1 / 2 : ℝ)
  have h := hA.div hB (Real.exp_pos _).ne'
  have hexp : Real.exp (1 / 2) / Real.exp (-1 / 2) = Real.exp 1 := by
    rw [← Real.exp_sub]; norm_num
  rw [hexp] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have e1 : 1 + (1 / 2 : ℝ) / k = (2 * k + 1) / (2 * k) := by
    field_simp
  have e2 : 1 + (-1 / 2 : ℝ) / k = (2 * k - 1) / (2 * k) := by
    first
      | (field_simp; ring)
      | field_simp
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hne : (2 * (k : ℝ) - 1) ≠ 0 := ne_of_gt (by linarith)
  simp only [Pi.div_apply]
  rw [← div_pow, e1, e2]
  congr 1
  first
    | (field_simp; ring)
    | field_simp

/-- §2.1: punto fisso della frazione continua con coefficiente 7 (x > 0). -/
theorem fixed_point_iff (x : ℝ) (hx : 0 < x) :
    x = 1 + 7 / (7 + 7 / x) ↔ x ^ 2 - x - 1 = 0 := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hx1 : x + 1 ≠ 0 := ne_of_gt (by linarith)
  have hd : (7 + 7 / x) ≠ 0 := ne_of_gt (by positivity)
  have key : 7 / (7 + 7 / x) = x / (x + 1) := by
    rw [div_eq_div_iff hd hx1]
    field_simp
    try ring
  have e : 1 + x / (x + 1) = (2 * x + 1) / (x + 1) := by
    field_simp
    try ring
  rw [key, e, eq_div_iff hx1]
  constructor <;> intro h <;> nlinarith [h]

/-- §2.1: la radice positiva e' (1+√5)/2. -/
theorem pos_root_golden (x : ℝ) (hx : 0 < x) (h : x ^ 2 - x - 1 = 0) :
    x = (1 + Real.sqrt 5) / 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 1 < Real.sqrt 5 := by
    by_contra hc
    have hc' : Real.sqrt 5 ≤ 1 := not_lt.mp hc
    nlinarith [Real.sqrt_nonneg 5, h5]
  have hfac : (x - (1 + Real.sqrt 5) / 2) * (x - (1 - Real.sqrt 5) / 2) = 0 := by
    nlinarith [h, h5]
  rcases mul_eq_zero.mp hfac with h1 | h1
  · linarith
  · exfalso
    linarith

/-- Conclusione §2.1: il punto fisso positivo e' esattamente Φ. -/
theorem fixed_point_is_golden (x : ℝ) (hx : 0 < x) :
    x = 1 + 7 / (7 + 7 / x) ↔ x = (1 + Real.sqrt 5) / 2 := by
  rw [fixed_point_iff x hx]
  constructor
  · exact pos_root_golden x hx
  · intro h
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    rw [h]
    nlinarith [h5]
