import OMAStatements.S_independent_transversals_count_at_twice_maximum_degree
import Mathlib

/-
# Removing a part by a priority rule

Credit: @NikitaSergeev07

Conjecture 4 of Cames van Batenburg, Haxell, Kang and Wdowinski,
https://arxiv.org/abs/2611.21966. For related removal questions see
Section 11 of the paper at
https://github.com/Sinity/independent-transversals/blob/main/paper/independent-transversals.tex.
For a different reduction by degree saturation see #383005 (R2).
Neither boundedly many parts nor a bounded degree is assumed here.

Remove a part and assign each remaining vertex a rank (lower means higher priority) and d distinct
compatible labels in the removed part. In auxiliary graph t, a vertex must
protect its t-th label only against vertices with lower or equal priority.
Every independent transversal of that graph lifts by selecting a vertex
of minimum rank. We encode the index t in the lift,
so the counts of d potentially different graphs can be added.

An injective table of symmetric assignments gives the required degree bound
without any regularity assumption on the remaining graph. A concrete family
comes from translations outside a difference set in an elementary abelian
2-group. Neither equal neighbourhoods nor a cyclic ordering is required.

The residual hypotheses require every priority assignment to overflow some
degree budget. H1 handles the case without a heavy link in a system of at
least four parts, and smaller systems. In H2, every link with at least d²
edges must also have a compatible pair whose fibre is too small for the
row and column estimate proved below. Both hypotheses are implications,
and neither is proved here.
-/

open OMA.S_independent_transversals_count_at_twice_maximum_degree

namespace TransversalBounds

open Finset
variable {n d : ℕ}

/-- Count a family of transversal lifts. The extra coordinate encodes
the index of the member of the family used in the lift. -/
private theorem count_lifts {k : ℕ} (G : SimpleGraph (Fin (n + 1) × Fin (2 * d))) (i : Fin (n + 1))
    (H : Fin k → SimpleGraph (Fin n × Fin (2 * d)))
    (x : Fin k → (Fin n → Fin (2 * d)) → Fin (2 * d))
    (hx : ∀ f, Function.Injective fun t => x t f)
    (hH : ∀ t (f : Fin n → Fin (2 * d)),
      (∀ j k, j ≠ k → ¬ (H t).Adj (j, f j) (k, f k)) →
      (∀ j k, j ≠ k → ¬ G.Adj (i.succAbove j, f j) (i.succAbove k, f k)) ∧
       ∀ j, ¬ G.Adj (i, x t f) (i.succAbove j, f j)) :
    (∑ t, transversalCount n d (H t)) ≤ transversalCount (n + 1) d G := by
  classical
  let S (t : Fin k) := univ.filter (fun f : Fin n → Fin (2 * d) =>
    ∀ j k, j ≠ k → ¬ (H t).Adj (j, f j) (k, f k))
  let T := univ.filter (fun f : Fin (n + 1) → Fin (2 * d) =>
    ∀ j k, j ≠ k → ¬ G.Adj (j, f j) (k, f k))
  let L (w : Fin k × (Fin n → Fin (2 * d))) : Fin (n + 1) → Fin (2 * d) :=
    i.insertNth (α := fun _ => Fin (2 * d)) (x w.1 w.2) w.2
  have Linj : Function.Injective L := by
    rintro ⟨s, f⟩ ⟨t, g⟩ he
    have e : f = g := by
      funext j
      simpa only [L, Fin.insertNth_apply_succAbove] using congrFun he (i.succAbove j)
    subst g
    have h : s = t := hx f (by
      simpa only [L, Fin.insertNth_apply_same] using congrFun he i)
    rw [h]
  have hL : ∀ t f, f ∈ S t → L (t, f) ∈ T := by
    intro t f hf
    obtain ⟨hp, hq⟩ := hH t f (mem_filter.mp hf).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [Fin.forall_iff_succAbove i]
    constructor
    · rw [Fin.forall_iff_succAbove i]
      exact ⟨fun h => False.elim (h rfl), fun j _ => by
        simpa only [L, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using hq j⟩
    · intro j
      rw [Fin.forall_iff_succAbove i]
      refine ⟨fun _ h => hq j ?_, ?_⟩
      · simpa only [L, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using h.symm
      · intro k h
        simpa only [L, Fin.insertNth_apply_succAbove] using
          hp j k (fun e => h (congrArg i.succAbove e))
  let F : (Σ t, ↥(S t)) → ↥T := fun ⟨t, f⟩ => ⟨L (t, f.val), hL t f.val f.property⟩
  have hF : Function.Injective F := by
    rintro ⟨s, ⟨f, hf⟩⟩ ⟨t, ⟨g, hg⟩⟩ he
    have hp : (s, f) = (t, g) := Linj (congrArg Subtype.val he)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    rfl
  have h := Fintype.card_le_of_injective F hF
  simpa only [Fintype.card_sigma, Fintype.card_coe, S, T, transversalCount] using h


/-- To restore part `i`, use the chosen vertex of minimum priority.
Each remaining vertex proposes `k` distinct labels, each compatible with
that vertex. In the graph for proposal `t`, keep all old edges between
different parts, and protect a proposal only from vertices that could be
chosen together with its proposer at that priority. No hypothesis on
degrees or neighbourhood multiplicities is needed for this inequality. -/
theorem priority_bound {k : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin (n + 1) × Fin (2 * d))) (i : Fin (n + 1))
    (rank : Fin n × Fin (2 * d) → ℕ)
    (label : Fin n × Fin (2 * d) → Fin k → Fin (2 * d))
    (hinj : ∀ u, Function.Injective (label u))
    (hfree : ∀ u t, ¬ G.Adj (i, label u t) (i.succAbove u.1, u.2))
    (H : Fin k → SimpleGraph (Fin n × Fin (2 * d)))
    (hcover : ∀ t u v, u.1 ≠ v.1 →
      G.Adj (i.succAbove u.1, u.2) (i.succAbove v.1, v.2) ∨
      rank u ≤ rank v ∧ G.Adj (i, label u t) (i.succAbove v.1, v.2) →
      (H t).Adj u v) :
    (∑ t, transversalCount n d (H t)) ≤ transversalCount (n + 1) d G := by
  classical
  have pick (f : Fin n → Fin (2 * d)) :
      ∃ j, ∀ l, rank (j, f j) ≤ rank (l, f l) := by
    obtain ⟨j, _, hj⟩ := exists_min_image univ (fun j => rank (j, f j))
      ⟨⟨0, hn⟩, mem_univ _⟩
    exact ⟨j, fun l => hj l (mem_univ _)⟩
  let x (t : Fin k) (f : Fin n → Fin (2 * d)) :=
    label ((pick f).choose, f (pick f).choose) t
  refine count_lifts G i H x (fun f => hinj _) ?_
  intro t f hf
  constructor
  · intro j l hjl hadj
    exact hf j l hjl (hcover t (j, f j) (l, f l) hjl (.inl hadj))
  · intro l hadj
    by_cases h : (pick f).choose = l
    · subst l
      exact hfree _ t hadj
    exact hf _ _ h (hcover t ((pick f).choose, f (pick f).choose) (l, f l) h
      (.inr ⟨(pick f).choose_spec l, hadj⟩))

/-- A sufficient local condition for deleting a part without changing
the degree parameter. Count the union of the original neighbours and
the proposals that conflict, ignoring pairs within a single part.
The condition is individual to each vertex and each proposal. -/
theorem priority_step (hn : 1 ≤ n)
    (G : SimpleGraph (Fin (n + 1) × Fin (2 * d))) (i : Fin (n + 1))
    (rank : Fin n × Fin (2 * d) → ℕ)
    (label : Fin n × Fin (2 * d) → Fin d → Fin (2 * d))
    (hinj : ∀ u, Function.Injective (label u))
    (hfree : ∀ u t, ¬ G.Adj (i, label u t) (i.succAbove u.1, u.2))
    (hcap : open Classical in
      ∀ t (u : Fin n × Fin (2 * d)),
        (univ.filter fun v : Fin n × Fin (2 * d) =>
          u.1 ≠ v.1 ∧
          (G.Adj (i.succAbove u.1, u.2) (i.succAbove v.1, v.2) ∨
            rank u ≤ rank v ∧ G.Adj (i, label u t) (i.succAbove v.1, v.2) ∨
            rank v ≤ rank u ∧ G.Adj (i, label v t) (i.succAbove u.1, u.2))).card ≤ d)
    (ih : ∀ H : SimpleGraph (Fin n × Fin (2 * d)),
      (∀ v, degree H v ≤ d) → 2 * d ^ n ≤ transversalCount n d H) :
    2 * d ^ (n + 1) ≤ transversalCount (n + 1) d G := by
  classical
  let H (t : Fin d) : SimpleGraph (Fin n × Fin (2 * d)) := {
    Adj := fun u v => u.1 ≠ v.1 ∧
      (G.Adj (i.succAbove u.1, u.2) (i.succAbove v.1, v.2) ∨
        rank u ≤ rank v ∧ G.Adj (i, label u t) (i.succAbove v.1, v.2) ∨
        rank v ≤ rank u ∧ G.Adj (i, label v t) (i.succAbove u.1, u.2))
    symm := by
      constructor
      rintro u v ⟨hne, h | h | h⟩
      · exact ⟨hne.symm, .inl h.symm⟩
      · exact ⟨hne.symm, .inr (.inr h)⟩
      · exact ⟨hne.symm, .inr (.inl h)⟩
    loopless := by
      constructor
      exact fun _ h => h.1 rfl }
  calc
    2 * d ^ (n + 1) = ∑ _ : Fin d, 2 * d ^ n := by simp [pow_succ]; ring
    _ ≤ ∑ t, transversalCount n d (H t) := by
      refine sum_le_sum fun t _ => ih _ ?_
      intro u
      unfold degree
      refine (card_le_card ?_).trans (hcap t u)
      intro v hv
      exact mem_filter.mpr
        ((@mem_filter _ ((H t).Adj u) (fun _ => Classical.propDecidable _) _ _).mp hv)
    _ ≤ transversalCount (n + 1) d G := by
      refine priority_bound hn G i rank label hinj hfree H ?_
      rintro t u v huv (h | h)
      · exact ⟨huv, .inl h⟩
      · exact ⟨huv, .inr (.inl h)⟩

/-- Let `S` contain the external neighbours of part `i`. For each of
`d` assignments of labels to vertices of `S`, suppose the assignment
is injective and induces a symmetric, loopless conflict relation on `S`.
The assigned labels at a fixed vertex must also be pairwise distinct.
When `S` has size `2*d`, each assignment is a permutation after indexing
`S`. Edges among the remaining parts are unrestricted up to degree `d`. -/
theorem symmetric_step (hn : 1 ≤ n)
    (G : SimpleGraph (Fin (n + 1) × Fin (2 * d))) (hG : ∀ v, degree G v ≤ d)
    (i : Fin (n + 1)) (S : Finset (Fin n × Fin (2 * d)))
    (hs : ∀ u y, G.Adj (i, y) (i.succAbove u.1, u.2) → u ∈ S)
    (label : Fin n × Fin (2 * d) → Fin d → Fin (2 * d))
    (hrow : ∀ u, Function.Injective (label u))
    (hcol : ∀ t, Set.InjOn (fun u => label u t) S)
    (hfree : ∀ u t, ¬ G.Adj (i, label u t) (i.succAbove u.1, u.2))
    (hsym : ∀ u ∈ S, ∀ v ∈ S, ∀ t,
      G.Adj (i, label u t) (i.succAbove v.1, v.2) ↔
      G.Adj (i, label v t) (i.succAbove u.1, u.2))
    (ih : ∀ H : SimpleGraph (Fin n × Fin (2 * d)),
      (∀ v, degree H v ≤ d) → 2 * d ^ n ≤ transversalCount n d H) :
    2 * d ^ (n + 1) ≤ transversalCount (n + 1) d G := by
  classical
  let V := Fin n × Fin (2 * d)
  let W := Fin (n + 1) × Fin (2 * d)
  let keep (u : V) : W := (i.succAbove u.1, u.2)
  let rank (u : V) : ℕ := if u ∈ S then 0 else 1
  have earlier {u v : V} (huv : rank u ≤ rank v) (hv : v ∈ S) : u ∈ S := by
    by_contra hu
    simp [rank, hv, hu] at huv
  refine priority_step hn G i rank label hrow hfree ?_ ih
  intro t u
  let old (v : V) := G.Adj (keep u) (keep v)
  let p (v : V) : W := if old v then keep v else (i, label v t)
  have charge {v : V} (hv : ¬old v)
      (h : old v ∨
        rank u ≤ rank v ∧ G.Adj (i, label u t) (keep v) ∨
        rank v ≤ rank u ∧ G.Adj (i, label v t) (keep u)) :
      v ∈ S ∧ G.Adj (i, label v t) (keep u) := by
    rcases h with h | ⟨hl, ha⟩ | ⟨hl, ha⟩
    · exact (hv h).elim
    · have hvs := hs v _ ha
      exact ⟨hvs, (hsym u (earlier hl hvs) v hvs t).mp ha⟩
    · exact ⟨earlier hl (hs u _ ha), ha⟩
  have hk (v : V) : (keep v).1 ≠ i := Fin.succAbove_ne i v.1
  have bound := hG (keep u)
  unfold degree at bound
  refine (card_le_card_of_injOn p ?_ ?_).trans bound
  · intro v hv
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_cases h : old v
    · simpa only [p, if_pos h] using h
    · rw [show p v = (i, label v t) by simp only [p, if_neg h]]
      exact (charge h (mem_filter.mp hv).2.2).2.symm
  · intro v hv w hw he
    by_cases hv' : old v
    · by_cases hw' : old w
      · simp only [p, if_pos hv', if_pos hw'] at he
        exact Prod.ext (Fin.succAbove_right_injective (congrArg Prod.fst he))
          (congrArg (fun z : W => z.2) he)
      · simp only [p, if_pos hv', if_neg hw'] at he
        exact (hk v (congrArg Prod.fst he)).elim
    · by_cases hw' : old w
      · simp only [p, if_neg hv', if_pos hw'] at he
        exact (hk w (congrArg Prod.fst he.symm)).elim
      · simp only [p, if_neg hv', if_neg hw'] at he
        exact hcol t (charge hv' (mem_filter.mp hv).2.2).1
          (charge hw' (mem_filter.mp hw).2.2).1 (congrArg (fun z : W => z.2) he)

/-- Index the labels of part `i` by a finite abelian group of exponent
two. Index the external support `S` injectively by the same group. Join
a label `y` to a supported vertex with index `x` precisely when `x+y`
belongs to a fixed set of size at most `d`. Any `d` different shifts
outside that set give symmetric assignments. -/
theorem additive_step {L : Type*} [AddCommGroup L] [Fintype L]
    (hexp : ∀ x : L, x + x = 0) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin (n + 1) × Fin (2 * d))) (hG : ∀ v, degree G v ≤ d)
    (i : Fin (n + 1)) (e : L ≃ Fin (2 * d))
    (S : Finset (Fin n × Fin (2 * d)))
    (index : Fin n × Fin (2 * d) → L) (hindex : Set.InjOn index S)
    (D : Finset L) (hD : D.card ≤ d)
    (hlink : ∀ y u, G.Adj (i, e y) (i.succAbove u.1, u.2) ↔
      u ∈ S ∧ index u + y ∈ D)
    (ih : ∀ H : SimpleGraph (Fin n × Fin (2 * d)),
      (∀ v, degree H v ≤ d) → 2 * d ^ n ≤ transversalCount n d H) :
    2 * d ^ (n + 1) ≤ transversalCount (n + 1) d G := by
  classical
  have hc : Fintype.card ↥(Dᶜ) ≥ d := by
    rw [Fintype.card_coe, card_compl, Fintype.card_congr e, Fintype.card_fin]
    omega
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d) ≤ Fintype.card ↥(Dᶜ) by simpa using hc)
  let label (u : Fin n × Fin (2 * d)) (t : Fin d) := e (index u + (c t).val)
  refine symmetric_step hn G hG i S ?_ label ?_ ?_ ?_ ?_ ih
  · intro u y h
    obtain ⟨z, rfl⟩ := e.surjective y
    exact ((hlink z u).mp h).1
  · intro u s t h
    exact c.injective (Subtype.ext (add_left_cancel (e.injective h)))
  · intro t u hu v hv h
    exact hindex hu hv (add_right_cancel (e.injective h))
  · intro u t h
    have hc' := ((hlink (index u + (c t).val) u).mp h).2
    rw [← add_assoc, hexp, zero_add] at hc'
    exact mem_compl.mp (c t).property hc'
  · intro u hu v hv t
    simp only [label, hlink, hu, hv, true_and, add_left_comm (index v) (index u)]

end TransversalBounds

open scoped Classical

namespace PairExtension

open Finset

private theorem score_ordered {x y d : ℕ} (h : x ≤ y) (hy : y ≤ d) :
    (x*x + d*x) + (y*y + d*y) ≤ 2 * (d*y + x*y) := by
  zify at *
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show (0 : ℤ) ≤ d + x - y by omega)]

private theorem score {x y d : ℕ} (hx : x ≤ d) (hy : y ≤ d) :
    (x*x + d*x) + (y*y + d*y) ≤ 2 * (d * max x y + x*y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    exact score_ordered h hy
  · rw [max_eq_left h, mul_comm x y, add_comm (x*x + d*x)]
    exact score_ordered h hx

private theorem row_total {d : ℕ} (F : Fin (2*d) → Fin (2*d) → Prop)
    (u : Fin (2*d) → ℕ) (hu : ∀ i, (univ.filter (F i)).card ≤ u i) :
    (∑ i, ∑ j, if F i j then u i else 0) ≤ ∑ i, u i * u i := by
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hu i)

/-- The capacity left on all permissible pairs after charging forbidden
pairs to their row and column budgets. -/
theorem allowed_weight {d : ℕ} (F : Fin (2*d) → Fin (2*d) → Prop)
    (u v : Fin (2*d) → ℕ)
    (hu : ∀ i, (univ.filter (F i)).card ≤ u i) (hu' : ∀ i, u i ≤ d)
    (hv : ∀ j, (univ.filter (fun i => F i j)).card ≤ v j) (hv' : ∀ j, v j ≤ d) :
    d^2 * ((∑ i, u i) + ∑ j, v j) ≤
      ∑ i, ∑ j, if F i j then 0 else d * max (u i) (v j) + u i*v j := by
  have hr := row_total F u hu
  have hc := row_total (fun j i => F i j) v hv
  rw [sum_comm] at hc
  have h : (∑ i, ∑ j, ((u i*u i + d*u i) + (v j*v j + d*v j))) ≤
      ∑ i, ∑ j, (2 * (if F i j then 0 else d * max (u i) (v j) + u i*v j) +
        2*d*((if F i j then u i else 0) + (if F i j then v j else 0))) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases hij : F i j
    · simp only [if_pos hij, mul_zero, zero_add]
      nlinarith [Nat.mul_le_mul_right (u i) (hu' i), Nat.mul_le_mul_right (v j) (hv' j)]
    · simpa only [if_neg hij, add_zero, mul_zero] using score (hu' i) (hv' j)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, ← mul_sum] at h
  have he := Nat.mul_le_mul_left (2*d) (Nat.add_le_add hr hc)
  linarith

/-- Transfer a weighted lower bound on two-coordinate fibres to the
conjectured lower bound for all transversals. The row and column budgets
may exceed the actual forbidden degrees. -/
theorem transfer {n d : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n × Fin (2*d)))
    (i j : Fin n) (u v : Fin (2*d) → ℕ)
    (hu : ∀ x, (univ.filter (fun y => G.Adj (i,x) (j,y))).card ≤ u x)
    (hu' : ∀ x, u x ≤ d)
    (hv : ∀ y, (univ.filter (fun x => G.Adj (i,x) (j,y))).card ≤ v y)
    (hv' : ∀ y, v y ≤ d)
    (hs : 2*d^2 ≤ (∑ x, u x) + ∑ y, v y)
    (hc : ∀ x y, ¬ G.Adj (i,x) (j,y) →
      (d * max (u x) (v y) + u x*v y) * d^(n-4) ≤
        (univ.filter (fun f : Fin n → Fin (2*d) =>
          (∀ a b, a ≠ b → ¬ G.Adj (a,f a) (b,f b)) ∧ f i = x ∧ f j = y)).card) :
    2*d^n ≤ transversalCount n d G := by
  let F (x y : Fin (2*d)) := G.Adj (i,x) (j,y)
  let T := univ.filter (fun f : Fin n → Fin (2*d) =>
    ∀ a b, a ≠ b → ¬ G.Adj (a,f a) (b,f b))
  have hcard : transversalCount n d G = ∑ x, ∑ y,
      (T.filter (fun f => f i = x ∧ f j = y)).card := by
    change T.card = _
    rw [card_eq_sum_card_fiberwise (s := T) (t := univ) (f := fun f => f i)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun x _ => ?_
    rw [card_eq_sum_card_fiberwise (s := T.filter (fun f => f i = x)) (t := univ)
      (f := fun f => f j) (fun _ _ => mem_univ _)]
    simp only [filter_filter]
  rw [hcard]
  calc
    2*d^n = (d^2 * (2*d^2)) * d^(n-4) := by
      conv => lhs; rw [show n = 4+(n-4) by omega, pow_add]
      ring
    _ ≤ (d^2 * ((∑ x, u x) + ∑ y, v y)) * d^(n-4) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
    _ ≤ (∑ x, ∑ y, if F x y then 0 else d * max (u x) (v y) + u x*v y) * d^(n-4) :=
      Nat.mul_le_mul_right _ (allowed_weight F u v hu hu' hv hv')
    _ ≤ _ := by
      simp only [sum_mul]
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      split
      · simp
      · rename_i h
        simpa only [T, filter_filter] using hc x y h

/-- A row of any two-part conflict graph is bounded by the degree
in the ambient graph. -/
theorem row_le {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2*d)))
    (hG : ∀ v, degree G v ≤ d) (i j : Fin n) (x : Fin (2*d)) :
    (univ.filter (fun y => G.Adj (i,x) (j,y))).card ≤ d := by
  refine le_trans ?_ (hG (i,x))
  unfold degree
  exact card_le_card_of_injOn (fun y => (j,y))
    (fun y hy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩)
    (fun _ _ _ _ h => (Prod.mk.inj h).2)

private theorem transpose_card {α : Type} [Fintype α] (F : α → α → Prop) :
    (∑ x, (univ.filter (F x)).card) =
      ∑ y, (univ.filter (fun x => F x y)).card := by
  simp only [card_filter]
  exact sum_comm

/-- At every heavy link in a counterexample, some compatible pair
has strictly fewer than its budgeted number of extensions. -/
theorem failed_link {n d : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n × Fin (2*d)))
    (hG : ∀ v, degree G v ≤ d) (hbad : ¬ 2*d^n ≤ transversalCount n d G)
    (i j : Fin n)
    (hd : d^2 ≤ ∑ x, (univ.filter (fun y => G.Adj (i,x) (j,y))).card) :
    let u := fun x => (univ.filter (fun y => G.Adj (i,x) (j,y))).card
    let v := fun y => (univ.filter (fun x => G.Adj (i,x) (j,y))).card
    ∃ x y, ¬ G.Adj (i,x) (j,y) ∧
        (univ.filter (fun f : Fin n → Fin (2*d) =>
          (∀ a b, a ≠ b → ¬ G.Adj (a,f a) (b,f b)) ∧ f i = x ∧ f j = y)).card <
          (d * max (u x) (v y) + u x*v y) * d^(n-4) := by
  intro u v
  by_contra! h
  apply hbad
  refine transfer hn G i j u v (fun _ => le_rfl) (row_le G hG i j) (fun _ => le_rfl)
    ?_ ?_ (fun x y hxy => h x y hxy)
  · intro y
    have he : (univ.filter (fun x => G.Adj (i,x) (j,y))) =
        (univ.filter (fun x => G.Adj (j,y) (i,x))) := by
      ext
      simp only [mem_filter, mem_univ, true_and, G.adj_comm]
    unfold v
    rw [he]
    exact row_le G hG j i y
  · have hs : (∑ x, u x) = ∑ y, v y := transpose_card (fun x y => G.Adj (i,x) (j,y))
    rw [← hs, two_mul]
    exact Nat.add_le_add hd hd

end PairExtension

namespace OMA.R_independent_transversals_count_at_twice_maximum_degree_R3

open Finset
open scoped Classical

/-- No heavy link when there are at least four parts. -/
def H1 : Prop := ∀ n d : ℕ, 1 ≤ n → 1 ≤ d →
  ∀ G : SimpleGraph (Fin (n+1) × Fin (2*d)), (∀ v, degree G v ≤ d) →
  (∀ (i : Fin (n+1)) (rank : Fin n × Fin (2*d) → ℕ)
    (label : Fin n × Fin (2*d) → Fin d → Fin (2*d)),
    (∀ u, Function.Injective (label u)) →
    (∀ u t, ¬ G.Adj (i, label u t) (i.succAbove u.1, u.2)) →
    ∃ (t : Fin d) (u : Fin n × Fin (2*d)),
      d < (univ.filter fun v : Fin n × Fin (2*d) =>
        u.1 ≠ v.1 ∧ (G.Adj (i.succAbove u.1, u.2) (i.succAbove v.1, v.2) ∨
          rank u ≤ rank v ∧ G.Adj (i,label u t) (i.succAbove v.1,v.2) ∨
          rank v ≤ rank u ∧ G.Adj (i,label v t) (i.succAbove u.1,u.2))).card) →
  let e := fun i j : Fin (n+1) => ∑ x, (univ.filter (fun y => G.Adj (i,x) (j,y))).card
  (3 ≤ n → ∀ i j, i ≠ j → e i j < d^2) →
  2*d^(n+1) ≤ transversalCount (n+1) d G

/-- At every heavy link there is a deficient fibre. -/
def H2 : Prop := ∀ n d : ℕ, 1 ≤ n → 1 ≤ d →
  ∀ G : SimpleGraph (Fin (n+1) × Fin (2*d)), (∀ v, degree G v ≤ d) →
  (∀ (i : Fin (n+1)) (rank : Fin n × Fin (2*d) → ℕ)
    (label : Fin n × Fin (2*d) → Fin d → Fin (2*d)),
    (∀ u, Function.Injective (label u)) →
    (∀ u t, ¬ G.Adj (i, label u t) (i.succAbove u.1, u.2)) →
    ∃ (t : Fin d) (u : Fin n × Fin (2*d)),
      d < (univ.filter fun v : Fin n × Fin (2*d) =>
        u.1 ≠ v.1 ∧ (G.Adj (i.succAbove u.1, u.2) (i.succAbove v.1, v.2) ∨
          rank u ≤ rank v ∧ G.Adj (i,label u t) (i.succAbove v.1,v.2) ∨
          rank v ≤ rank u ∧ G.Adj (i,label v t) (i.succAbove u.1,u.2))).card) →
  let e := fun i j : Fin (n+1) => ∑ x, (univ.filter (fun y => G.Adj (i,x) (j,y))).card
  3 ≤ n →
  (∃ i j, i ≠ j ∧ d^2 ≤ e i j) →
  (∀ i j, i ≠ j → d^2 ≤ e i j →
    let u := fun x => (univ.filter (fun y => G.Adj (i,x) (j,y))).card
    let v := fun y => (univ.filter (fun x => G.Adj (i,x) (j,y))).card
    ∃ x y, ¬ G.Adj (i,x) (j,y) ∧
        (univ.filter (fun f : Fin (n+1) → Fin (2*d) =>
          (∀ a b, a ≠ b → ¬ G.Adj (a,f a) (b,f b)) ∧ f i = x ∧ f j = y)).card <
          (d * max (u x) (v y) + u x*v y) * d^(n+1-4)) →
  2*d^(n+1) ≤ transversalCount (n+1) d G

theorem main : H1 → H2 → type_of% @OMA.S_independent_transversals_count_at_twice_maximum_degree.main := by
  intro h₁ h₂ k d hk hd G hG hmax
  clear hmax
  induction k with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      unfold transversalCount
      rw [filter_true_of_mem]
      · simp
      · intro f _ i j hij
        omega
    have hn' : 1 ≤ n := by omega
    by_contra hb
    have block : ∀ (i : Fin (n+1)) (rank : Fin n × Fin (2*d) → ℕ)
          (label : Fin n × Fin (2*d) → Fin d → Fin (2*d)),
          (∀ u, Function.Injective (label u)) →
          (∀ u t, ¬ G.Adj (i, label u t) (i.succAbove u.1, u.2)) →
          ∃ (t : Fin d) (u : Fin n × Fin (2*d)),
            d < (univ.filter fun v : Fin n × Fin (2*d) =>
              u.1 ≠ v.1 ∧ (G.Adj (i.succAbove u.1, u.2) (i.succAbove v.1, v.2) ∨
                rank u ≤ rank v ∧ G.Adj (i,label u t) (i.succAbove v.1,v.2) ∨
                rank v ≤ rank u ∧ G.Adj (i,label v t) (i.succAbove u.1,u.2))).card := by
      intro i rank label hinj hfree
      by_contra! h
      exact hb (TransversalBounds.priority_step hn' G i rank label hinj hfree h (ih hn'))
    let e := fun i j : Fin (n+1) => ∑ x, (univ.filter (fun y => G.Adj (i,x) (j,y))).card
    by_cases hc : 3 ≤ n ∧ ∃ i j, i ≠ j ∧ d^2 ≤ e i j
    · exact hb (h₂ n d hn' hd G hG block hc.1 hc.2
        (fun i j _ h => PairExtension.failed_link (by omega) G hG hb i j h))
    · apply hb
      refine h₁ n d hn' hd G hG block ?_
      intro h i j hij
      exact lt_of_not_ge (fun hge => hc ⟨h, i, j, hij, hge⟩)

end OMA.R_independent_transversals_count_at_twice_maximum_degree_R3
