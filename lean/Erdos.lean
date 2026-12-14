import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

open SimpleGraph

/-- Un numero naturale è una potenza di 2 maggiore o uguale a 4 -/
def IsPowOfTwoGeFour (n : ℕ) : Prop :=
  ∃ k : ℕ, k ≥ 2 ∧ n = 2 ^ k

/-- Enunciato formale della Congettura di Erdős–Gyárfás:
    Ogni grafo semplice finito con grado minimo ≥ 3 contiene un ciclo
    la cui lunghezza è una potenza di 2. -/
theorem erdos_gyarfas_conjecture
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h_deg : ∀ v : V, 3 ≤ G.degree v) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ IsPowOfTwoGeFour p.length := by
  -- Qui sta il problema aperto: ad oggi non esiste una dimostrazione generale.
  sorry