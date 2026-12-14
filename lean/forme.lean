/-!
# Grammatiche di incollamento: primo strato verificabile

Questa è la base minimale, senza dipendenze esterne, per la strategia
“grammatiche di incollamento e invarianti di grafo”.

L’idea è modellare una regola di incollamento come un grafo orientato:
ogni nodo rappresenta un pezzo `C_i × [0,1]`, ogni arco rappresenta
un’identificazione tra l’estremità finale di un pezzo e l’iniziale di un altro.

Qui formalizziamo:
- percorsi nel grafo;
- raggiungibilità;
- cicli;
- invarianza di percorsi, raggiungibilità e cicli sotto un cambio di etichette;
- un esempio concreto di grafo con ciclo.
-/

/-- Un grafo orientato su `n` nodi, rappresentato da una matrice booleana. -/
def Graph (n : Nat) := Fin n → Fin n → Bool

/-- Un percorso di lunghezza `k` da `i` a `j` nel grafo `g`. -/
def Graph.path {n : Nat} (g : Graph n) (i j : Fin n) : Nat → Prop
  | 0 => i = j
  | k + 1 => ∃ m : Fin n, g.path i m k ∧ g m j = true

/-- `j` è raggiungibile da `i` se esiste un percorso da `i` a `j`. -/
def Graph.reachable {n : Nat} (g : Graph n) (i j : Fin n) : Prop :=
  ∃ k : Nat, g.path i j k

/-- Il grafo contiene un ciclo se esiste un arco `i → j`
    e `j` è raggiungibile da `i`. -/
def Graph.hasCycle {n : Nat} (g : Graph n) : Prop :=
  ∃ i j : Fin n, g i j = true ∧ g.reachable j i

/-- I percorsi sono preservati da una rietichettatura dei nodi
    che preserva gli archi. -/
theorem Graph.path_iso {n : Nat} {g h : Graph n}
    (f : Fin n → Fin n)
    (hedge : ∀ i j, g i j = h (f i) (f j)) :
    ∀ (k : Nat) (i j : Fin n),
      g.path i j k → h.path (f i) (f j) k := by
  intro k
  induction k with
  | zero =>
    intro i j hp
    exact congrArg f hp
  | succ k ih =>
    intro i j hp
    obtain ⟨m, hm, hstep⟩ := hp
    refine ⟨f m, ih i m hm, ?_⟩
    rw [← hedge m j]
    exact hstep

/-- La raggiungibilità è preservata dalla stessa rietichettatura. -/
theorem Graph.reachable_iso {n : Nat} {g h : Graph n}
    (f : Fin n → Fin n)
    (hedge : ∀ i j, g i j = h (f i) (f j))
    (i j : Fin n) (hr : g.reachable i j) :
    h.reachable (f i) (f j) := by
  obtain ⟨k, hp⟩ := hr
  exact ⟨k, path_iso f hedge k i j hp⟩

/-- L’esistenza di un ciclo è preservata dalla rietichettatura. -/
theorem Graph.hasCycle_iso {n : Nat} {g h : Graph n}
    (f : Fin n → Fin n)
    (hedge : ∀ i j, g i j = h (f i) (f j))
    (hc : g.hasCycle) :
    h.hasCycle := by
  obtain ⟨i, j, hstep, hr⟩ := hc
  refine ⟨f i, f j, ?_, reachable_iso f hedge j i hr⟩
  rw [← hedge i j]
  exact hstep

/-- Concatenazione di percorsi: se `i → j` in `a` passi
    e `j → k` in `b` passi, allora `i → k` in `a + b` passi. -/
theorem Graph.path_trans {n : Nat} (g : Graph n) {i j : Fin n} {a : Nat}
    (h1 : g.path i j a) :
    ∀ (k : Fin n) (b : Nat), g.path j k b → g.path i k (a + b) := by
  intro k b
  induction b generalizing k with
  | zero =>
    intro h2
    have h2' : j = k := h2
    subst h2'
    exact h1
  | succ b ih =>
    intro h2
    have h2' : ∃ m : Fin n, g.path j m b ∧ g m k = true := h2
    obtain ⟨m, hm, hstep⟩ := h2'
    refine ⟨m, ?_, hstep⟩
    exact ih m hm

/-- La raggiungibilità è transitiva. -/
theorem Graph.reachable_trans {n : Nat} (g : Graph n) {i j k : Fin n}
    (h1 : g.reachable i j) (h2 : g.reachable j k) :
    g.reachable i k := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact ⟨a + b, path_trans g ha k b hb⟩

/-- Ogni nodo è raggiungibile da sé stesso. -/
theorem Graph.reachable_refl {n : Nat} (g : Graph n) (i : Fin n) :
    g.reachable i i :=
  ⟨0, rfl⟩

/-- Esempio: un grafo con due nodi e archi `0 → 1`, `1 → 0`. -/
def twoCycle : Graph 2 := fun i j =>
  if i = 0 ∧ j = 1 then true
  else if i = 1 ∧ j = 0 then true
  else false

/-- Il grafo `twoCycle` contiene un ciclo. -/
theorem twoCycle_hasCycle : twoCycle.hasCycle := by
  refine ⟨0, 1, ?_, ?_⟩
  · simp [twoCycle]
  · refine ⟨1, ?_⟩
    refine ⟨1, rfl, ?_⟩
    simp [twoCycle]

/-- Il grafo `twoCycle` ha un percorso di lunghezza `2` da `0` a `0`. -/
theorem twoCycle_reachable : twoCycle.reachable 0 0 := by
  refine ⟨2, ?_⟩
  refine ⟨1, ?_, ?_⟩
  · refine ⟨0, rfl, ?_⟩
    simp [twoCycle]
  · simp [twoCycle]

open Graph

/-!
# Secondo strato: grammatiche con etichette di torsione

Ora modelliamo una grammatica di incollamento come:
- un grafo di incollamenti (`edge`);
- un’etichetta di torsione per ogni incollamento (`twist`).

Il punto chiave è separare:
- la struttura combinatoria degli incollamenti (`edge`);
- i dati di orientazione/torsione (`twist`).

Dimostriamo che la raggiungibilità e l’esistenza di cicli
dipendono solo da `edge`, non da `twist`.
-/

structure GluingGrammar (n : Nat) where
  edge : Fin n → Fin n → Bool
  twist : Fin n → Fin n → Nat

/-- Il grafo orientato sottostante a una grammatica. -/
def grammarGraph {n : Nat} (g : GluingGrammar n) : Graph n :=
  g.edge

/-- Inverte tutte le etichette di torsione, lasciando invariato il grafo. -/
def flipTwists {n : Nat} (g : GluingGrammar n) : GluingGrammar n :=
  ⟨g.edge, fun i j => g.twist i j + 1⟩

theorem flipTwists_edge {n : Nat} (g : GluingGrammar n) :
    (flipTwists g).edge = g.edge :=
  rfl

/-- La raggiungibilità dipende solo dal grafo, non dalle torsioni. -/
theorem reachable_ignores_twist {n : Nat} {g h : GluingGrammar n}
    (hedge : g.edge = h.edge) (i j : Fin n) :
    (grammarGraph g).reachable i j ↔ (grammarGraph h).reachable i j := by
  constructor
  · intro hr
    exact reachable_iso (fun x => x)
      (fun a b => congrFun (congrFun hedge a) b) i j hr
  · intro hr
    exact reachable_iso (fun x => x)
      (fun a b => congrFun (congrFun hedge.symm a) b) i j hr

/-- Anche l’esistenza di cicli dipende solo dal grafo. -/
theorem hasCycle_ignores_twist {n : Nat} {g h : GluingGrammar n}
    (hedge : g.edge = h.edge) :
    (grammarGraph g).hasCycle ↔ (grammarGraph h).hasCycle := by
  constructor
  · intro hc
    exact hasCycle_iso (fun x => x)
      (fun a b => congrFun (congrFun hedge a) b) hc
  · intro hc
    exact hasCycle_iso (fun x => x)
      (fun a b => congrFun (congrFun hedge.symm a) b) hc

/-- Invertire tutte le torsioni non cambia la raggiungibilità. -/
theorem flipTwists_reachable {n : Nat} (g : GluingGrammar n) (i j : Fin n) :
    (grammarGraph (flipTwists g)).reachable i j ↔
    (grammarGraph g).reachable i j :=
  reachable_ignores_twist (hedge := flipTwists_edge g) i j

/-- Invertire tutte le torsioni non cambia l’esistenza di cicli. -/
theorem flipTwists_hasCycle {n : Nat} (g : GluingGrammar n) :
    (grammarGraph (flipTwists g)).hasCycle ↔
    (grammarGraph g).hasCycle :=
  hasCycle_ignores_twist (hedge := flipTwists_edge g)

/-- Esempio: grammatica con due nodi e archi in entrambe le direzioni. -/
def exampleGrammar : GluingGrammar 2 :=
  ⟨fun i j =>
    if i = 0 ∧ j = 1 then true
    else if i = 1 ∧ j = 0 then true
    else false,
   fun i j =>
    if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 0 then 0
    else 0⟩

/-- La grammatica di esempio contiene un ciclo. -/
theorem exampleGrammar_hasCycle :
    (grammarGraph exampleGrammar).hasCycle := by
  refine ⟨0, 1, ?_, ?_⟩
  · simp [grammarGraph, exampleGrammar]
  · refine ⟨1, ?_⟩
    refine ⟨1, rfl, ?_⟩
    simp [grammarGraph, exampleGrammar]

/-- Invertire le torsioni preserva il ciclo dell’esempio. -/
theorem exampleGrammar_flipTwists_hasCycle :
    (grammarGraph (flipTwists exampleGrammar)).hasCycle :=
  (flipTwists_hasCycle exampleGrammar).1 exampleGrammar_hasCycle


/-!
# Terzo strato: torsione lungo un percorso

Definiamo la torsione totale lungo un percorso,
come somma delle torsioni dei suoi incollamenti.

Dimostriamo che invertire tutte le torsioni
aumenta la torsione totale di un percorso
esattamente del numero di incollamenti attraversati.
-/

def pathTwist {n : Nat} (g : GluingGrammar n) : List (Fin n) → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => g.twist a b + pathTwist g (b :: rest)

theorem pathTwist_flipTwists_cons {n : Nat} (g : GluingGrammar n) :
    ∀ (l : List (Fin n)) (a : Fin n),
      pathTwist (flipTwists g) (a :: l)
        = pathTwist g (a :: l) + l.length := by
  intro l
  induction l with
  | nil =>
    intro a
    rfl
  | cons b tl ih =>
    intro a
    show (g.twist a b + 1) + pathTwist (flipTwists g) (b :: tl)
      = (g.twist a b + pathTwist g (b :: tl)) + (tl.length + 1)
    rw [ih b]
    omega

example : pathTwist exampleGrammar [0, 1, 0] = 1 := by
  simp [pathTwist, exampleGrammar]


/-!
# Quarto strato: torsione lungo i cicli

Definiamo la torsione lungo un ciclo chiuso
come la torsione totale del percorso che lo percorre.

Dimostriamo che la parità della torsione lungo un ciclo
di lunghezza pari è invariante sotto l’inversione globale delle torsioni.
-/

def cycleTwist {n : Nat} (g : GluingGrammar n) (a : Fin n) (l : List (Fin n)) : Nat :=
  pathTwist g (a :: l)

theorem cycleTwist_parity_flipTwists {n : Nat} (g : GluingGrammar n)
    (a : Fin n) (l : List (Fin n)) (hlen : l.length % 2 = 0) :
    (cycleTwist (flipTwists g) a l) % 2 = (cycleTwist g a l) % 2 := by
  show (pathTwist (flipTwists g) (a :: l)) % 2 = (pathTwist g (a :: l)) % 2
  rw [pathTwist_flipTwists_cons g l a]
  omega

example : (cycleTwist (flipTwists exampleGrammar) 0 [1, 0]) % 2
    = (cycleTwist exampleGrammar 0 [1, 0]) % 2 := by
  apply cycleTwist_parity_flipTwists
  simp


/-!
# Quinto strato: parità della torsione e separazione

Definiamo la parità della torsione lungo un ciclo.
Dimostriamo che l’inversione globale delle torsioni:
- preserva la parità sui cicli pari;
- la inverte sui cicli dispari.

Questo fornisce un invariante che può distinguere grammatiche
con lo stesso grafo ma torsioni diverse.
-/

def twistParity {n : Nat} (g : GluingGrammar n) (a : Fin n) (l : List (Fin n)) : Nat :=
  cycleTwist g a l % 2

theorem twistParity_flipTwists_even {n : Nat} (g : GluingGrammar n)
    (a : Fin n) (l : List (Fin n)) (hlen : l.length % 2 = 0) :
    twistParity (flipTwists g) a l = twistParity g a l := by
  show (pathTwist (flipTwists g) (a :: l)) % 2 = (pathTwist g (a :: l)) % 2
  rw [pathTwist_flipTwists_cons g l a]
  omega

theorem twistParity_flipTwists_odd {n : Nat} (g : GluingGrammar n)
    (a : Fin n) (l : List (Fin n)) (hlen : l.length % 2 = 1) :
    twistParity (flipTwists g) a l = (twistParity g a l + 1) % 2 := by
  show (pathTwist (flipTwists g) (a :: l)) % 2
      = ((pathTwist g (a :: l)) % 2 + 1) % 2
  rw [pathTwist_flipTwists_cons g l a]
  omega

/-- Grammatica a triangolo: ciclo dispari 0 → 1 → 2 → 0. -/
def triangleGrammar : GluingGrammar 3 :=
  ⟨fun i j =>
    if i = 0 ∧ j = 1 then true
    else if i = 1 ∧ j = 2 then true
    else if i = 2 ∧ j = 0 then true
    else false,
   fun i j =>
    if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 2 then 0
    else if i = 2 ∧ j = 0 then 0
    else 0⟩

/-- Sul ciclo dispari, l’inversione globale cambia la parità. -/
example : twistParity (flipTwists triangleGrammar) 0 [1, 2, 0]
    = (twistParity triangleGrammar 0 [1, 2, 0] + 1) % 2 := by
  apply twistParity_flipTwists_odd
  simp

/-!
# Sesto strato: invarianti di torsione modulo k

Generalizziamo la parità a un invariante modulo `k`.
Dimostriamo che uno scostamento costante `c` delle torsioni
sposta l’invariante di `c * lunghezza del ciclo`, modulo `k`.
-/

def shiftTwists {n : Nat} (g : GluingGrammar n) (c : Nat) : GluingGrammar n :=
  ⟨g.edge, fun i j => g.twist i j + c⟩

def twistMod {n : Nat} (g : GluingGrammar n) (k : Nat) (a : Fin n) (l : List (Fin n)) : Nat :=
  cycleTwist g a l % k

theorem pathTwist_shiftTwists_cons {n : Nat} (g : GluingGrammar n) (c : Nat) :
    ∀ (l : List (Fin n)) (a : Fin n),
      pathTwist (shiftTwists g c) (a :: l)
        = pathTwist g (a :: l) + c * l.length := by
  intro l
  induction l with
  | nil =>
    intro a
    simp [pathTwist]
  | cons b tl ih =>
    intro a
    show (g.twist a b + c) + pathTwist (shiftTwists g c) (b :: tl)
      = (g.twist a b + pathTwist g (b :: tl)) + c * (tl.length + 1)
    rw [ih b, Nat.mul_add, Nat.mul_one]
    omega

theorem twistMod_shiftTwists {n : Nat} (g : GluingGrammar n) (c k : Nat)
    (a : Fin n) (l : List (Fin n)) :
    twistMod (shiftTwists g c) k a l
      = (twistMod g k a l + c * l.length) % k := by
  show (pathTwist (shiftTwists g c) (a :: l)) % k
      = ((pathTwist g (a :: l)) % k + c * l.length) % k
  rw [pathTwist_shiftTwists_cons g c l a, ← Nat.mod_add_mod]

/-!
# Settimo strato: quando lo scostamento non cambia l’invariante

Dimostriamo che uno scostamento costante `c` delle torsioni
non cambia l’invariante `twistMod` modulo `k`
se `c * lunghezza del ciclo` è divisibile per `k`.

Questo è il primo criterio di classificazione:
due grammatiche con lo stesso grafo e torsioni che differiscono
di una costante `c` hanno lo stesso invariante
sui cicli la cui lunghezza moltiplicata per `c` è divisibile per `k`.
-/

theorem twistMod_shiftTwists_eq {n : Nat} (g : GluingGrammar n) (c k : Nat)
    (a : Fin n) (l : List (Fin n)) (h : (c * l.length) % k = 0) :
    twistMod (shiftTwists g c) k a l = twistMod g k a l := by
  show (pathTwist (shiftTwists g c) (a :: l)) % k
      = (pathTwist g (a :: l)) % k
  rw [pathTwist_shiftTwists_cons g c l a, Nat.add_mod, h]
  simp

/-- Sul triangolo, uno scostamento di 1 con modulo 3 non cambia l’invariante. -/
example : twistMod (shiftTwists triangleGrammar 1) 3 0 [1, 2, 0]
    = twistMod triangleGrammar 3 0 [1, 2, 0] := by
  apply twistMod_shiftTwists_eq
  simp
/-!
# Ottavo strato: ciclo chiuso e rotazione

Ridefiniamo la torsione di un ciclo chiuso includendo
esplicitamente l’arco di chiusura.

Poi dimostriamo che la torsione del ciclo è invariante per rotazione.
-/

def closedCycleTwist {n : Nat} (g : GluingGrammar n) (a : Fin n) (l : List (Fin n)) : Nat :=
  pathTwist g (a :: l ++ [a])

theorem pathTwist_cons_append {n : Nat} (g : GluingGrammar n) (a b : Fin n) :
    ∀ (tl : List (Fin n)) (c : Fin n),
      pathTwist g (c :: ((tl ++ [a]) ++ [b]))
        = pathTwist g (c :: (tl ++ [a])) + g.twist a b := by
  intro tl
  induction tl with
  | nil =>
    intro c
    simp [pathTwist, Nat.add_comm]
  | cons d tl' ih =>
    intro c
    show g.twist c d + pathTwist g (d :: ((tl' ++ [a]) ++ [b]))
      = g.twist c d + pathTwist g (d :: (tl' ++ [a])) + g.twist a b
    rw [ih d, Nat.add_assoc]

theorem pathTwist_snoc_assoc {n : Nat} (g : GluingGrammar n) (b : Fin n)
    (rest : List (Fin n)) (a : Fin n) :
    pathTwist g (b :: ((rest ++ [a]) ++ [b]))
      = pathTwist g (b :: (rest ++ [a])) + g.twist a b := by
  rw [pathTwist_cons_append g a b rest b]

theorem closedCycleTwist_rotate {n : Nat} (g : GluingGrammar n) (a b : Fin n)
    (rest : List (Fin n)) :
    closedCycleTwist g a (b :: rest) = closedCycleTwist g b (rest ++ [a]) := by
  show pathTwist g (a :: b :: rest ++ [a])
      = pathTwist g (b :: ((rest ++ [a]) ++ [b]))
  rw [pathTwist_snoc_assoc]
  show g.twist a b + pathTwist g (b :: (rest ++ [a]))
      = pathTwist g (b :: (rest ++ [a])) + g.twist a b
  rw [Nat.add_comm]

/-!
# Nono strato: invariante del ciclo chiuso sotto scostamento globale

Applichiamo la formula di trasformazione al ciclo chiuso.
Il percorso chiuso `a :: l ++ [a]` ha lunghezza `l.length + 1`,
quindi lo scostamento globale `c` sposta l’invariante di
`c * (l.length + 1)`, modulo `k`.
-/

theorem closedTwistMod_shiftTwists {n : Nat} (g : GluingGrammar n) (c k : Nat)
    (a : Fin n) (l : List (Fin n)) :
    twistMod (shiftTwists g c) k a (l ++ [a])
      = (twistMod g k a (l ++ [a]) + c * (l.length + 1)) % k := by
  rw [twistMod_shiftTwists g c k a (l ++ [a]), List.length_append, List.length_singleton]

/-!
# Decimo strato: invarianza per scostamenti multipli di k

Se lo scostamento globale `c` è un multiplo di `k`,
allora l’invariante `twistMod` non cambia.

Questo è un criterio di classificazione:
grammatiche con lo stesso grafo e torsioni che differiscono
di un multiplo di `k` hanno lo stesso invariante.
-/

theorem twistMod_shiftTwists_invariant {n : Nat} (g : GluingGrammar n) (c k : Nat)
    (a : Fin n) (l : List (Fin n)) (hc : c % k = 0) :
    twistMod (shiftTwists g c) k a l = twistMod g k a l := by
  rw [twistMod_shiftTwists g c k a l]
  have h : c = k * (c / k) := by
    have hdm := Nat.div_add_mod c k
    rw [hc, Nat.add_zero] at hdm
    exact hdm.symm
  rw [h, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  show (cycleTwist g a l % k) % k = cycleTwist g a l % k
  rw [Nat.mod_mod]

/-!
# Undicesimo strato: separazione tra grammatiche

Due grammatiche con lo stesso grafo possono essere distinte
dall’invariante `twistMod`, quando lo scostamento non è un multiplo di k.

Esempio: il triangolo con torsioni (1,0,0) e la sua variante
con torsioni (2,1,1) sono distinti modulo 2.
-/

example : twistMod (shiftTwists triangleGrammar 1) 2 0 [1, 2, 0]
    ≠ twistMod triangleGrammar 2 0 [1, 2, 0] := by
  simp [twistMod, cycleTwist, pathTwist, triangleGrammar, shiftTwists]