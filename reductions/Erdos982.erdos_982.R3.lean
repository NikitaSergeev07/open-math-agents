import FormalConjectures.ErdosProblems.«982»
import Mathlib

/-! A circular core splits the pinned distance problem into two geometric cases.
In an even polygon with two points outside the chosen core, failure of the
distance bound pairs every core point with another at the same distance from
each exterior vertex different from the center. From every core vertex, each
exterior distance must already occur inside the core. In a polygon without such
a core, every vertex of a counterexample has three equidistant neighbors.
The orientation and deletion lemmas follow reduction Erdos982.erdos_982.R1. -/

namespace OMA.R_Erdos982_erdos_982_R3

open EuclideanGeometry

private lemma circle_fiber_card_le_two {ι : Type*} (p : ι → EuclideanSpace ℝ (Fin 2))
    (hinj : Function.Injective p) (vertices : Finset ι)
    {center vertex : EuclideanSpace ℝ (Fin 2)} (hne : center ≠ vertex)
    {radius : ℝ} (hon : ∀ i ∈ vertices, dist (p i) center = radius) (r : ℝ) :
    (vertices.filter (fun i => dist vertex (p i) = r)).card ≤ 2 := by
  by_contra! h
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h
  rw [Finset.mem_filter] at ha hb hc
  have third := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    (V := EuclideanSpace ℝ (Fin 2)) finrank_euclideanSpace_fin hne (hinj.ne hab)
    (hon a ha.1) (hon b hb.1) (hon c hc.1)
    (dist_comm _ _ |>.trans ha.2) (dist_comm _ _ |>.trans hb.2) (dist_comm _ _ |>.trans hc.2)
  exact third.elim (fun hca => hac (hinj hca.symm)) (fun hcb => hbc (hinj hcb.symm))

private lemma many_distances_to_circle {ι : Type*} (p : ι → EuclideanSpace ℝ (Fin 2))
    (hinj : Function.Injective p) (vertices : Finset ι)
    {center vertex : EuclideanSpace ℝ (Fin 2)} (hne : center ≠ vertex)
    {radius : ℝ} (hon : ∀ i ∈ vertices, dist (p i) center = radius) :
    vertices.card ≤ 2 * (vertices.image (fun i => dist vertex (p i))).card := by
  by_contra! h
  rw [Nat.mul_comm] at h
  obtain ⟨r, _, hr⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun i (hi : i ∈ vertices) => Finset.mem_image_of_mem (fun j => dist vertex (p j)) hi) h
  exact (circle_fiber_card_le_two p hinj vertices hne hon r).not_gt hr

/-- Odd from even by deleting the last vertex. -/
private theorem ccw_succ {m k : Nat}
    (H : ∀ p : Fin m → ℝ², Function.Injective p → IsCcwConvexPolygon p →
      ∃ v : Fin m, k ≤ ({d : ℝ | ∃ j, j ≠ v ∧ d = dist (p v) (p j)}).ncard)
    (p : Fin (m + 1) → ℝ²) (hinj : Function.Injective p) (hp : IsCcwConvexPolygon p) :
    ∃ v : Fin (m + 1), k ≤ ({d : ℝ | ∃ j, j ≠ v ∧ d = dist (p v) (p j)}).ncard := by
  set q : Fin m → ℝ² := fun i => p (Fin.castSucc i) with hq
  have hqinj : Function.Injective q := fun a b h => Fin.castSucc_injective _ (hinj h)
  have hqc : IsCcwConvexPolygon q := by
    intro i j k hij hjk
    exact hp (Fin.castSucc_lt_castSucc_iff.mpr hij) (Fin.castSucc_lt_castSucc_iff.mpr hjk)
  obtain ⟨v, hv⟩ := H q hqinj hqc
  refine ⟨Fin.castSucc v, le_trans hv (Set.ncard_le_ncard ?_ ?_)⟩
  · rintro d ⟨j, hj, rfl⟩
    exact ⟨Fin.castSucc j, fun h => hj (Fin.castSucc_injective _ h), rfl⟩
  · apply (Set.finite_range (fun j : Fin (m + 1) => dist (p (Fin.castSucc v)) (p j))).subset
    rintro d ⟨j, -, rfl⟩
    exact ⟨j, rfl⟩

/-- For both orientations, `IsConvexPolygon p` means `p` or `i ↦ p (-i)` is counterclockwise. -/
private theorem of_ccw {n k : Nat} [NeZero n]
    (H : ∀ p : Fin n → ℝ², Function.Injective p → IsCcwConvexPolygon p →
      ∃ v : Fin n, k ≤ ({d : ℝ | ∃ j, j ≠ v ∧ d = dist (p v) (p j)}).ncard)
    (p : Fin n → ℝ²) (hinj : Function.Injective p) (hp : IsConvexPolygon p) :
    ∃ v : Fin n, k ≤ ({d : ℝ | ∃ j, j ≠ v ∧ d = dist (p v) (p j)}).ncard := by
  rcases hp with hccw | hcw
  · exact H p hinj hccw
  · set q : Fin n → ℝ² := fun i => p (-i) with hq
    have hqinj : Function.Injective q := fun a b hab => neg_injective (hinj hab)
    obtain ⟨v, hv⟩ := H q hqinj hcw
    refine ⟨-v, ?_⟩
    have hset : {d : ℝ | ∃ j, j ≠ v ∧ d = dist (q v) (q j)} =
        {d : ℝ | ∃ j, j ≠ (-v) ∧ d = dist (p (-v)) (p j)} := by
      ext d
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨-j, fun h => hj (neg_injective h), rfl⟩
      · rintro ⟨j, hj, rfl⟩
        refine ⟨-j, fun h => hj (by rw [← h, neg_neg]), ?_⟩
        simp only [hq, neg_neg]
    rw [← hset]
    exact hv

/-- n = 3 (and any n ≥ 2): some vertex has at least one distance. -/
private theorem one_le {n : Nat} [NeZero n] (hn : 2 ≤ n) (p : Fin n → ℝ²) : ∃ v : Fin n, 1 ≤ ({d : ℝ | ∃ j, j ≠ v ∧ d = dist (p v) (p j)}).ncard := by
  refine ⟨⟨0, by omega⟩, ?_⟩
  have hfin : ({d : ℝ | ∃ j, j ≠ ⟨0, by omega⟩ ∧ d = dist (p ⟨0, by omega⟩) (p j)}).Finite := by
    apply (Set.finite_range (fun j : Fin n => dist (p ⟨0, by omega⟩) (p j))).subset
    rintro d ⟨j, -, rfl⟩
    exact ⟨j, rfl⟩
  have hne : ({d : ℝ | ∃ j, j ≠ ⟨0, by omega⟩ ∧ d = dist (p ⟨0, by omega⟩) (p j)}).Nonempty :=
    ⟨_, ⟨⟨1, by omega⟩, fun h => by simp [Fin.ext_iff] at h, rfl⟩⟩
  exact (Set.ncard_pos hfin).mpr hne

/-- Resolve the circular-core configurations with paired equal distances. -/
def H1 : Prop := ∀ m : ℕ, 2 ≤ m → ∀ p : Fin (2 * m) → ℝ²,
  Function.Injective p → IsCcwConvexPolygon p →
  ∀ (S : Finset (Fin (2 * m))) (c : ℝ²) (r : ℝ),
    (S.card + 2 = 2 * m ∧ 0 < r ∧ ∀ j ∈ S, dist (p j) c = r) →
    (∀ v, v ∉ S → c ≠ p v → ∀ j ∈ S, ∃ t ∈ S, t ≠ j ∧ dist (p v) (p t) = dist (p v) (p j)) →
    (∀ j ∈ S, ∀ v, v ∉ S → ∃ t ∈ S, t ≠ j ∧ dist (p j) (p t) = dist (p j) (p v)) →
    ∃ v, m ≤ ({d : ℝ | ∃ j, j ≠ v ∧ d = dist (p v) (p j)}).ncard

/-- Exclude a counterexample with no such core and a triple at every vertex. -/
def H2 : Prop := ∀ m : ℕ, 2 ≤ m → ∀ p : Fin (2 * m) → ℝ²,
  Function.Injective p → IsCcwConvexPolygon p →
  (¬ ∃ (S : Finset (Fin (2 * m))) (c : ℝ²) (r : ℝ),
    (S.card + 2 = 2 * m ∧ 0 < r ∧ ∀ j ∈ S, dist (p j) c = r)) →
  (∀ v, ∃ d : ℝ, 2 < ((Finset.univ.erase v).filter (fun j => dist (p v) (p j) = d)).card) →
    ∃ v, m ≤ ({d : ℝ | ∃ j, j ≠ v ∧ d = dist (p v) (p j)}).ncard

lemma all_images {n : ℕ} (p : Fin n → ℝ²) (v : Fin n) :
    ((Finset.univ.erase v).image (fun j => dist (p v) (p j))).card =
      ({d : ℝ | ∃ j, j ≠ v ∧ d = dist (p v) (p j)}).ncard := by
  classical
  rw [← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  ext d
  simp [eq_comm]

private lemma core_pairs {m : ℕ} {p : Fin (2 * m) → ℝ²} (hi : Function.Injective p)
    {S : Finset (Fin (2 * m))} {c : ℝ²} {r : ℝ}
    (hcore : S.card + 2 = 2 * m ∧ 0 < r ∧ ∀ j ∈ S, dist (p j) c = r)
    (bad : ∀ v, ({d : ℝ | ∃ j, j ≠ v ∧ d = dist (p v) (p j)}).ncard < m) :
    ∀ v, v ∉ S → c ≠ p v → ∀ j ∈ S, ∃ t ∈ S, t ≠ j ∧ dist (p v) (p t) = dist (p v) (p j) := by
  classical
  intro v hv hc j hj
  let f := fun t => dist (p v) (p t)
  let A := (Finset.univ.erase v).image f
  have hA : A.card < m := (all_images p v).trans_lt (bad v)
  have hmem : f j ∈ A := Finset.mem_image_of_mem f (Finset.mem_erase.mpr
    ⟨fun h => hv (h ▸ hj), Finset.mem_univ _⟩)
  by_contra! h
  have sub : (S.erase j).image f ⊆ A.erase (f j) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨htj, htS⟩ := Finset.mem_erase.mp ht
    exact Finset.mem_erase.mpr ⟨h t htS htj, Finset.mem_image_of_mem f
      (Finset.mem_erase.mpr ⟨fun he => hv (he ▸ htS), Finset.mem_univ _⟩)⟩
  have bound := many_distances_to_circle p hi (S.erase j) hc
    (fun t ht => hcore.2.2 t (Finset.mem_erase.mp ht).2)
  change (S.erase j).card ≤ 2 * ((S.erase j).image f).card at bound
  have small := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem hmem] at small
  rw [Finset.card_erase_of_mem hj] at bound
  have size := hcore.1
  have pos := Finset.card_pos.mpr ⟨_, hmem⟩
  omega

/-- A new distance from an anchor on the circle already suffices. -/
private lemma anchor_chords {m : ℕ} {p : Fin (2 * m) → ℝ²} (hi : Function.Injective p)
    {S : Finset (Fin (2 * m))} {c : ℝ²} {r : ℝ}
    (core : S.card + 2 = 2 * m ∧ 0 < r ∧ ∀ j ∈ S, dist (p j) c = r)
    (bad : ∀ v, {d : ℝ | ∃ j, j ≠ v ∧ d = dist (p v) (p j)}.ncard < m)
    (j : Fin (2 * m)) (hj : j ∈ S) (v : Fin (2 * m)) (hv : v ∉ S) :
    ∃ t ∈ S, t ≠ j ∧ dist (p j) (p t) = dist (p j) (p v) := by
  classical
  let f := fun t => dist (p j) (p t)
  let A := (Finset.univ.erase j).image f
  have hA : A.card < m := (all_images p j).trans_lt (bad j)
  have hmem : f v ∈ A := Finset.mem_image_of_mem f
    (Finset.mem_erase.mpr ⟨fun he => hv (he ▸ hj), Finset.mem_univ _⟩)
  have hc : c ≠ p j := by
    rintro rfl
    exact core.2.1.ne' (by simpa using (core.2.2 j hj).symm)
  have bound := many_distances_to_circle p hi (S.erase j) hc
    (fun t ht => core.2.2 t (Finset.mem_erase.mp ht).2)
  change (S.erase j).card ≤ 2 * ((S.erase j).image f).card at bound
  by_contra! missing
  have sub : (S.erase j).image f ⊆ A.erase (f v) := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨htj, htS⟩ := Finset.mem_erase.mp ht
    exact Finset.mem_erase.mpr ⟨missing t htS htj,
      Finset.mem_image_of_mem f (Finset.mem_erase.mpr ⟨htj, Finset.mem_univ _⟩)⟩
  have small := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem hmem] at small
  rw [Finset.card_erase_of_mem hj] at bound
  have size := core.1
  have pos := Finset.card_pos.mpr ⟨_, hmem⟩
  omega

private lemma even_case (h₁ : H1) (h₂ : H2) {m : ℕ} (hm : 2 ≤ m)
    (p : Fin (2 * m) → ℝ²) (hi : Function.Injective p) (hc : IsCcwConvexPolygon p) :
    ∃ v, m ≤ ({d : ℝ | ∃ j, j ≠ v ∧ d = dist (p v) (p j)}).ncard := by
  classical
  by_contra! bad
  suffices yes : ∃ v, m ≤ ({d : ℝ | ∃ j, j ≠ v ∧ d = dist (p v) (p j)}).ncard by
    obtain ⟨v,hv⟩ := yes
    exact (bad v).not_ge hv
  by_cases core : ∃ (S : Finset (Fin (2 * m))) (c : ℝ²) (r : ℝ),
    (S.card + 2 = 2 * m ∧ 0 < r ∧ ∀ j ∈ S, dist (p j) c = r)
  · obtain ⟨S,c,r,h⟩ := core
    exact h₁ m hm p hi hc S c r h (core_pairs hi h bad) (anchor_chords hi h bad)
  · apply h₂ m hm p hi hc core
    intro v
    let T := Finset.univ.erase v
    let f := fun j => dist (p v) (p j)
    have hcard : T.card = 2 * m - 1 := by simp [T]
    have hsmall : (T.image f).card < m := (all_images p v).trans_lt (bad v)
    obtain ⟨d, _, hd⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (fun j (hj : j ∈ T) => Finset.mem_image_of_mem f hj)
      (show (T.image f).card * 2 < T.card by omega)
    exact ⟨d,hd⟩

theorem main : H1 → H2 → type_of% @Erdos982.erdos_982 := by
  intro h₁ h₂ n hn p hi hc
  let _ : NeZero n := ⟨by omega⟩
  apply of_ccw (p:=p) (hinj:=hi) (hp:=hc)
  intro q hq hccw
  by_cases tri : n=3
  · subst n
    exact one_le (by decide) q
  generalize he : n/2 = m
  have hm : 2 ≤ m := by omega
  have cases : n=2 * m ∨ n=2 * m+1 := by omega
  rcases cases with rfl | rfl
  · exact even_case h₁ h₂ hm q hq hccw
  · exact ccw_succ (even_case h₁ h₂ hm) q hq hccw

end OMA.R_Erdos982_erdos_982_R3
