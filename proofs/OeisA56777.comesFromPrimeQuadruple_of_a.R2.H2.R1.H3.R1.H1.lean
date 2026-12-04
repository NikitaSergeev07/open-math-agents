import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H3_R1
import Mathlib.Tactic
import Mathlib.Data.List.Prime
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.Coprime.Lemmas

/-! The two-square, five-factor partner case. -/

-- Proof component: SmallCore

namespace A056777

def shifted (r k : ℕ) : ℤ := ((r:ℤ)-k)^2*((r:ℤ)-k-1)-12

def NoSquare (k : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → 3*k<2*r → ¬ (r:ℤ)^2 ∣ shifted r k

theorem cube_small_one {k : ℕ} (l : List ℕ)
    (prod : l.prod=k^2*(k+1)+12) (ps : ∀ a ∈ l, Nat.Prime a)
    (bad : ∀ a ∈ l, 3*k<2*a → ¬ (a:ℤ)^2 ∣ shifted a k) : NoSquare k := by
  intro r hr hrk h
  obtain ⟨v,hv⟩ := h
  have C : (r:ℤ) ∣ (k:ℤ)^2*((k:ℤ)+1)+12 := by
    refine ⟨(r:ℤ)^2-(3*(k:ℤ)+1)*r+3*(k:ℤ)^2+2*k-(r:ℤ)*v,?_⟩
    unfold shifted at hv
    linear_combination -hv
  have D : r∣ k^2*(k+1)+12 := by exact_mod_cast C
  rw [← prod] at D
  have M := mem_list_primes_of_dvd_prod hr.prime (fun a ha => (ps a ha).prime) D
  exact bad r M hrk ⟨v,hv⟩

end A056777

-- Proof component: Small00

namespace A056777

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_2 : NoSquare 2 := by
  apply cube_small_one [2, 2, 2, 3] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_4 : NoSquare 4 := by
  apply cube_small_one [2, 2, 23] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_6 : NoSquare 6 := by
  apply cube_small_one [2, 2, 2, 3, 11] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_8 : NoSquare 8 := by
  apply cube_small_one [2, 2, 3, 7, 7] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_10 : NoSquare 10 := by
  apply cube_small_one [2, 2, 2, 139] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_12 : NoSquare 12 := by
  apply cube_small_one [2, 2, 3, 157] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_14 : NoSquare 14 := by
  apply cube_small_one [2, 2, 2, 3, 3, 41] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_16 : NoSquare 16 := by
  apply cube_small_one [2, 2, 1091] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_18 : NoSquare 18 := by
  apply cube_small_one [2, 2, 2, 3, 257] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_20 : NoSquare 20 := by
  apply cube_small_one [2, 2, 3, 701] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_22 : NoSquare 22 := by
  apply cube_small_one [2, 2, 2, 7, 199] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_24 : NoSquare 24 := by
  apply cube_small_one [2, 2, 3, 1201] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_26 : NoSquare 26 := by
  apply cube_small_one [2, 2, 2, 3, 761] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_28 : NoSquare 28 := by
  apply cube_small_one [2, 2, 11, 11, 47] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_30 : NoSquare 30 := by
  apply cube_small_one [2, 2, 2, 3, 1163] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_32 : NoSquare 32 := by
  apply cube_small_one [2, 2, 3, 3, 3, 313] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_34 : NoSquare 34 := by
  apply cube_small_one [2, 2, 2, 5059] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_36 : NoSquare 36 := by
  apply cube_small_one [2, 2, 3, 7, 571] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_38 : NoSquare 38 := by
  apply cube_small_one [2, 2, 2, 3, 2347] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_40 : NoSquare 40 := by
  apply cube_small_one [2, 2, 47, 349] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_42 : NoSquare 42 := by
  apply cube_small_one [2, 2, 2, 3, 29, 109] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_44 : NoSquare 44 := by
  apply cube_small_one [2, 2, 3, 53, 137] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_46 : NoSquare 46 := by
  apply cube_small_one [2, 2, 2, 12433] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_48 : NoSquare 48 := by
  apply cube_small_one [2, 2, 3, 97, 97] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_50 : NoSquare 50 := by
  apply cube_small_one [2, 2, 2, 3, 3, 7, 11, 23] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

end A056777

-- Proof component: Small01

namespace A056777

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_52 : NoSquare 52 := by
  apply cube_small_one [2, 2, 35831] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_54 : NoSquare 54 := by
  apply cube_small_one [2, 2, 2, 3, 41, 163] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_56 : NoSquare 56 := by
  apply cube_small_one [2, 2, 3, 14897] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_58 : NoSquare 58 := by
  apply cube_small_one [2, 2, 2, 43, 577] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_60 : NoSquare 60 := by
  apply cube_small_one [2, 2, 3, 18301] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
theorem small_62 : NoSquare 62 := by
  apply cube_small_one [2, 2, 2, 3, 10091] (by decide)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a h H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | (norm_num at H; done) | norm_num [shifted]

end A056777

-- Proof component: SmallMaster

namespace A056777

private theorem compact_0 {j : ℕ} (h1 : 1≤ j) (h2 : j≤25) : NoSquare (2*j) := by
  interval_cases j
  · exact small_2
  · exact small_4
  · exact small_6
  · exact small_8
  · exact small_10
  · exact small_12
  · exact small_14
  · exact small_16
  · exact small_18
  · exact small_20
  · exact small_22
  · exact small_24
  · exact small_26
  · exact small_28
  · exact small_30
  · exact small_32
  · exact small_34
  · exact small_36
  · exact small_38
  · exact small_40
  · exact small_42
  · exact small_44
  · exact small_46
  · exact small_48
  · exact small_50

private theorem compact_1 {j : ℕ} (h1 : 26≤ j) (h2 : j≤31) : NoSquare (2*j) := by
  interval_cases j
  · exact small_52
  · exact small_54
  · exact small_56
  · exact small_58
  · exact small_60
  · exact small_62

theorem shifted_cube_below_sixty_four {k : ℕ} (hk : k<64) (hk0 : 0<k)
    (he : Even k) : NoSquare k := by
  obtain ⟨j,hj⟩ := he
  have K : k=2*j := by omega
  rw [K]
  by_cases H : j≤25
  · exact compact_0 (by omega) H
  · exact compact_1 (by omega) (by omega)
end A056777

-- Proof component: BandSigns

namespace A056777

set_option maxHeartbeats 3000000 in
private def bandPoly (k v y : ℤ) := (v^2+3*v-9*y)*k^2+(2*v-6)*y*k+108*v+y^2

set_option maxHeartbeats 3000000 in
private theorem bandPoly_signs {k v : ℤ} (hk : 64≤ k) (hv : 1≤ v) (hw : v≤12) :
    let j := (v*(v+3))/9; 0<bandPoly k v j ∧ bandPoly k v (j+1)<0 := by
  have h0 : 0≤ k-64 := by omega
  interval_cases v <;> constructor
  ·
    change 0<((1^2+3*1-9*0)*k^2+(2*1-6)*0*k+108*1+0^2)
    have H : ((1^2+3*1-9*0)*k^2+(2*1-6)*0*k+108*1+0^2) = 4*(k-64)^2+512*(k-64)+16492 := by ring
    have Q : 0 < 4*(k-64)^2+512*(k-64)+16492 := by positivity
    linarith only [H,Q]
  ·
    change (1^2+3*1-9*1)*k^2+(2*1-6)*1*k+108*1+1^2<0
    have H : -((1^2+3*1-9*1)*k^2+(2*1-6)*1*k+108*1+1^2) = 5*(k-64)^2+644*(k-64)+20627 := by ring
    have Q : 0 < 5*(k-64)^2+644*(k-64)+20627 := by positivity
    linarith only [H,Q]
  ·
    change 0<((2^2+3*2-9*1)*k^2+(2*2-6)*1*k+108*2+1^2)
    have H : ((2^2+3*2-9*1)*k^2+(2*2-6)*1*k+108*2+1^2) = 1*(k-64)^2+126*(k-64)+4185 := by ring
    have Q : 0 < 1*(k-64)^2+126*(k-64)+4185 := by positivity
    linarith only [H,Q]
  ·
    change (2^2+3*2-9*2)*k^2+(2*2-6)*2*k+108*2+2^2<0
    have H : -((2^2+3*2-9*2)*k^2+(2*2-6)*2*k+108*2+2^2) = 8*(k-64)^2+1028*(k-64)+32804 := by ring
    have Q : 0 < 8*(k-64)^2+1028*(k-64)+32804 := by positivity
    linarith only [H,Q]
  ·
    change 0<((3^2+3*3-9*2)*k^2+(2*3-6)*2*k+108*3+2^2)
    have H : ((3^2+3*3-9*2)*k^2+(2*3-6)*2*k+108*3+2^2) = 0*(k-64)^2+0*(k-64)+328 := by ring
    have Q : 0 < 0*(k-64)^2+0*(k-64)+328 := by positivity
    linarith only [H,Q]
  ·
    change (3^2+3*3-9*3)*k^2+(2*3-6)*3*k+108*3+3^2<0
    have H : -((3^2+3*3-9*3)*k^2+(2*3-6)*3*k+108*3+3^2) = 9*(k-64)^2+1152*(k-64)+36531 := by ring
    have Q : 0 < 9*(k-64)^2+1152*(k-64)+36531 := by positivity
    linarith only [H,Q]
  ·
    change 0<((4^2+3*4-9*3)*k^2+(2*4-6)*3*k+108*4+3^2)
    have H : ((4^2+3*4-9*3)*k^2+(2*4-6)*3*k+108*4+3^2) = 1*(k-64)^2+134*(k-64)+4921 := by ring
    have Q : 0 < 1*(k-64)^2+134*(k-64)+4921 := by positivity
    linarith only [H,Q]
  ·
    change (4^2+3*4-9*4)*k^2+(2*4-6)*4*k+108*4+4^2<0
    have H : -((4^2+3*4-9*4)*k^2+(2*4-6)*4*k+108*4+4^2) = 8*(k-64)^2+1016*(k-64)+31808 := by ring
    have Q : 0 < 8*(k-64)^2+1016*(k-64)+31808 := by positivity
    linarith only [H,Q]
  ·
    change 0<((5^2+3*5-9*4)*k^2+(2*5-6)*4*k+108*5+4^2)
    have H : ((5^2+3*5-9*4)*k^2+(2*5-6)*4*k+108*5+4^2) = 4*(k-64)^2+528*(k-64)+17964 := by ring
    have Q : 0 < 4*(k-64)^2+528*(k-64)+17964 := by positivity
    linarith only [H,Q]
  ·
    change (5^2+3*5-9*5)*k^2+(2*5-6)*5*k+108*5+5^2<0
    have H : -((5^2+3*5-9*5)*k^2+(2*5-6)*5*k+108*5+5^2) = 5*(k-64)^2+620*(k-64)+18635 := by ring
    have Q : 0 < 5*(k-64)^2+620*(k-64)+18635 := by positivity
    linarith only [H,Q]
  ·
    change 0<((6^2+3*6-9*6)*k^2+(2*6-6)*6*k+108*6+6^2)
    have H : ((6^2+3*6-9*6)*k^2+(2*6-6)*6*k+108*6+6^2) = 0*(k-64)^2+36*(k-64)+2988 := by ring
    have Q : 0 < 0*(k-64)^2+36*(k-64)+2988 := by positivity
    linarith only [H,Q]
  ·
    change (6^2+3*6-9*7)*k^2+(2*6-6)*7*k+108*6+7^2<0
    have H : -((6^2+3*6-9*7)*k^2+(2*6-6)*7*k+108*6+7^2) = 9*(k-64)^2+1110*(k-64)+33479 := by ring
    have Q : 0 < 9*(k-64)^2+1110*(k-64)+33479 := by positivity
    linarith only [H,Q]
  ·
    change 0<((7^2+3*7-9*7)*k^2+(2*7-6)*7*k+108*7+7^2)
    have H : ((7^2+3*7-9*7)*k^2+(2*7-6)*7*k+108*7+7^2) = 7*(k-64)^2+952*(k-64)+33061 := by ring
    have Q : 0 < 7*(k-64)^2+952*(k-64)+33061 := by positivity
    linarith only [H,Q]
  ·
    change (7^2+3*7-9*8)*k^2+(2*7-6)*8*k+108*7+8^2<0
    have H : -((7^2+3*7-9*8)*k^2+(2*7-6)*8*k+108*7+8^2) = 2*(k-64)^2+192*(k-64)+3276 := by ring
    have Q : 0 < 2*(k-64)^2+192*(k-64)+3276 := by positivity
    linarith only [H,Q]
  ·
    change 0<((8^2+3*8-9*9)*k^2+(2*8-6)*9*k+108*8+9^2)
    have H : ((8^2+3*8-9*9)*k^2+(2*8-6)*9*k+108*8+9^2) = 7*(k-64)^2+986*(k-64)+35377 := by ring
    have Q : 0 < 7*(k-64)^2+986*(k-64)+35377 := by positivity
    linarith only [H,Q]
  ·
    change (8^2+3*8-9*10)*k^2+(2*8-6)*10*k+108*8+10^2<0
    have H : -((8^2+3*8-9*10)*k^2+(2*8-6)*10*k+108*8+10^2) = 2*(k-64)^2+156*(k-64)+828 := by ring
    have Q : 0 < 2*(k-64)^2+156*(k-64)+828 := by positivity
    linarith only [H,Q]
  ·
    change 0<((9^2+3*9-9*12)*k^2+(2*9-6)*12*k+108*9+12^2)
    have H : ((9^2+3*9-9*12)*k^2+(2*9-6)*12*k+108*9+12^2) = 0*(k-64)^2+144*(k-64)+10332 := by ring
    have Q : 0 < 0*(k-64)^2+144*(k-64)+10332 := by positivity
    linarith only [H,Q]
  ·
    change (9^2+3*9-9*13)*k^2+(2*9-6)*13*k+108*9+13^2<0
    have H : -((9^2+3*9-9*13)*k^2+(2*9-6)*13*k+108*9+13^2) = 9*(k-64)^2+996*(k-64)+25739 := by ring
    have Q : 0 < 9*(k-64)^2+996*(k-64)+25739 := by positivity
    linarith only [H,Q]
  ·
    change 0<((10^2+3*10-9*14)*k^2+(2*10-6)*14*k+108*10+14^2)
    have H : ((10^2+3*10-9*14)*k^2+(2*10-6)*14*k+108*10+14^2) = 4*(k-64)^2+708*(k-64)+30204 := by ring
    have Q : 0 < 4*(k-64)^2+708*(k-64)+30204 := by positivity
    linarith only [H,Q]
  ·
    change (10^2+3*10-9*15)*k^2+(2*10-6)*15*k+108*10+15^2<0
    have H : -((10^2+3*10-9*15)*k^2+(2*10-6)*15*k+108*10+15^2) = 5*(k-64)^2+430*(k-64)+5735 := by ring
    have Q : 0 < 5*(k-64)^2+430*(k-64)+5735 := by positivity
    linarith only [H,Q]
  ·
    change 0<((11^2+3*11-9*17)*k^2+(2*11-6)*17*k+108*11+17^2)
    have H : ((11^2+3*11-9*17)*k^2+(2*11-6)*17*k+108*11+17^2) = 1*(k-64)^2+400*(k-64)+22981 := by ring
    have Q : 0 < 1*(k-64)^2+400*(k-64)+22981 := by positivity
    linarith only [H,Q]
  ·
    change (11^2+3*11-9*18)*k^2+(2*11-6)*18*k+108*11+18^2<0
    have H : -((11^2+3*11-9*18)*k^2+(2*11-6)*18*k+108*11+18^2) = 8*(k-64)^2+736*(k-64)+12824 := by ring
    have Q : 0 < 8*(k-64)^2+736*(k-64)+12824 := by positivity
    linarith only [H,Q]
  ·
    change 0<((12^2+3*12-9*20)*k^2+(2*12-6)*20*k+108*12+20^2)
    have H : ((12^2+3*12-9*20)*k^2+(2*12-6)*20*k+108*12+20^2) = 0*(k-64)^2+360*(k-64)+24736 := by ring
    have Q : 0 < 0*(k-64)^2+360*(k-64)+24736 := by positivity
    linarith only [H,Q]
  ·
    change (12^2+3*12-9*21)*k^2+(2*12-6)*21*k+108*12+21^2<0
    have H : -((12^2+3*12-9*21)*k^2+(2*12-6)*21*k+108*12+21^2) = 9*(k-64)^2+774*(k-64)+10935 := by ring
    have Q : 0 < 9*(k-64)^2+774*(k-64)+10935 := by positivity
    linarith only [H,Q]

set_option maxHeartbeats 3000000 in
theorem shifted_cube_13_band {p r : ℤ} (hk0 : p+64≤ r) (pr : 0<r)
    (div : r^2 ∣ p^2*(p-1)-12) :
    13*r < 3*(r-p)^2+2*(r-p) := by
  let k := r-p
  let A := 3*k^2+2*k
  let C := k^2*(k+1)+12
  change 13*r<A
  have hk : 64≤ k := by dsimp [k]; omega
  have kp : 0<k := by omega
  have Ap : 0<A := by dsimp [A]; positivity
  have Cp : 0<C := by dsimp [C]; positivity
  have AA : 100*k≤ A := by
    have H := mul_nonneg (show 0≤ k-64 by omega) kp.le
    dsimp [A]
    nlinarith only [H,kp]
  have CAl : C<(k+1)*A := by
    have H : (k+1)*A-C = 2*(k-2)^3+16*(k-2)^2+42*(k-2)+24 := by
      dsimp [A,C]; ring
    have hz : 0≤ k-2 := by omega
    have P : 0 < 2*(k-2)^3+16*(k-2)^2+42*(k-2)+24 := by positivity
    linarith only [H,P]
  by_contra! h
  have rK : 2*(k+1)≤ r := by omega
  have CC : 2*C<r*A := by
    have H := mul_le_mul_of_nonneg_right rK Ap.le
    nlinarith only [H,CAl]
  have d : r^2 ∣ r*A-C := by
    obtain ⟨t, ht⟩ := div
    refine ⟨t-r+3*k+1, ?_⟩
    dsimp [A,C,k]
    linear_combination ht
  obtain ⟨v,hv⟩ := d
  have rv : 0<r^2 := by positivity
  have v0 : 1≤ v := by
    by_contra! H
    have K := mul_nonpos_of_nonneg_of_nonpos rv.le (show v≤0 by omega)
    linarith only [K,hv,CC,Cp]
  have v13 : v≤12 := by
    by_contra! H
    have H1 := mul_le_mul_of_nonneg_left (show 13≤ v by omega) rv.le
    have H2 := mul_le_mul_of_nonneg_left h pr.le
    nlinarith only [H1,H2,hv,Cp]
  let x := A-v*r
  have X : r*x=C := by dsimp [x]; linear_combination hv
  have x2 : 2*x≤ A := by
    by_contra! L
    have M := mul_lt_mul_of_pos_right L pr
    nlinarith only [M,X,CC]
  have E : x*(A-x)=v*C := by dsimp [x]; linear_combination v*X
  let j := v*(v+3)/9
  obtain ⟨lo,hi⟩ := bandPoly_signs hk v0 v13
  change 0<bandPoly k v j at lo
  change bandPoly k v (j+1)<0 at hi
  have J0 : 0≤ j := Int.ediv_nonneg (by positivity) (by decide)
  have J1 : j≤20 := by
    have H := mul_le_mul v13 (show v+3≤15 by omega)
      (show 0≤ v+3 by omega) (by decide : (0:ℤ)≤12)
    dsimp [j]; omega
  have K := mul_le_mul_of_nonneg_right v13 kp.le
  let Y := v*k+j
  have YY : 2*(Y+1)≤3*A := by dsimp [Y]; omega
  have PL : bandPoly k v j = 9*v*C-Y*(3*A-Y) := by
    unfold bandPoly; dsimp [A,C,Y]; ring
  have PH : bandPoly k v (j+1) = 9*v*C-(Y+1)*(3*A-(Y+1)) := by
    unfold bandPoly; dsimp [A,C,Y]; ring
  by_cases hx : 3*x≤ Y
  · have H := mul_nonneg (show 0≤ Y-3*x by omega) (show 0≤3*A-Y-3*x by omega)
    have J : (Y-3*x)*(3*A-Y-3*x) = Y*(3*A-Y)-9*v*C := by
      linear_combination -9*E
    linarith only [H,J,PL,lo]
  · have H := mul_nonneg (show 0≤3*x-(Y+1) by omega)
      (show 0≤3*A-3*x-(Y+1) by omega)
    have J : (3*x-(Y+1))*(3*A-3*x-(Y+1)) = 9*v*C-(Y+1)*(3*A-(Y+1)) := by
      linear_combination 9*E
    linarith only [H,J,PH,hi]

end A056777

-- Proof component: LargeAnalytic

namespace A056777

set_option maxHeartbeats 3000000 in
def bCoeff (r k : ℤ) := 2*k^2-r^3+r^2*(k^2-k+1)+r*(k^2-3*k)
set_option maxHeartbeats 3000000 in
def hCoeff (p r L : ℤ) := (r^2+r+2)*L+r*(r-1)*(2*r^3+2*r^2+2*r-p)

set_option maxHeartbeats 3000000 in
private theorem cube_two_B_bounds {r k : ℤ} (hr : 64≤ r) (hk : 64≤ k)
    (rk : 4*r≤ k^2) :
    7*r^2*k^2 < 10*bCoeff r k ∧ 10*bCoeff r k < 11*r^2*k^2 := by
  have P : 0<r := by omega
  have KP : 0<k := by omega
  have r2 : 0<r^2 := by positivity
  have k2 : 0<k^2 := by positivity
  have G := mul_le_mul_of_nonneg_left rk r2.le
  have K : 64*k≤ k^2 := by
    have H := mul_nonneg (show 0≤ k-64 by omega) KP.le
    nlinarith only [H]
  have K1 := mul_le_mul_of_nonneg_left K r2.le
  have K3 := mul_le_mul_of_nonneg_left (show 3*k≤ k^2 by omega) P.le
  have R : 64*r≤ r^2 := by
    have H := mul_nonneg (show 0≤ r-64 by omega) P.le
    nlinarith only [H]
  have R1 := mul_le_mul_of_nonneg_right R k2.le
  have R2 := mul_le_mul_of_nonneg_right (show 64≤ r^2 by linarith only [R,hr]) k2.le
  have R3 := mul_le_mul_of_nonneg_left (show 64≤ k^2 by linarith only [K,hk]) r2.le
  have P2 : 0<r^2*k^2 := by positivity
  have P3 : 0<r^3 := by positivity
  have P4 : 0<r^2*k := by positivity
  have P5 : 0<r*k := by positivity
  unfold bCoeff
  constructor <;> nlinarith only [G,K1,K3,R1,R2,R3,P2,P3,P4,P5,r2,k2]

set_option maxHeartbeats 3000000 in
private theorem cube_two_H_bounds {p r L : ℤ} (hr : 64≤ r) (hp : 0<p)
    (pr : p<r) (L0 : 0≤ L) (Lp : L≤ p) :
    19*r^5 < 10*hCoeff p r L ∧ 10*hCoeff p r L < 21*r^5 := by
  have P : 0<r := by omega
  have W : 0<r*(r-1) := mul_pos P (by omega)
  have Q : 0<r^2+r+2 := by positivity
  have F : 0<2*r^3+2*r^2+2*r-p := by
    have A : 0<r^3 := by positivity
    have B : 0<r^2 := by positivity
    linarith only [A,B,pr,P]
  have Low := mul_lt_mul_of_pos_left (show 2*r^3<2*r^3+2*r^2+2*r-p by
    have B : 0<r^2 := by positivity
    linarith only [B,pr,P]) W
  have Low2 := mul_nonneg Q.le L0
  have Up1 := mul_lt_mul_of_pos_left (show L<r by omega) Q
  have Up2 := mul_lt_mul_of_pos_left (show 2*r^3+2*r^2+2*r-p<2*r^3+2*r^2+2*r by omega) W
  have Up3 := mul_lt_mul_of_pos_right (show r*(r-1)<r^2 by nlinarith only [P])
    (show 0<2*r^3+2*r^2+2*r by positivity)
  have r4 : 0<r^4 := by positivity
  have r3 : 0<r^3 := by positivity
  have r2 : 0<r^2 := by positivity
  have A := mul_le_mul_of_nonneg_right hr r4.le
  have B := mul_le_mul_of_nonneg_right hr r3.le
  have D := mul_le_mul_of_nonneg_right hr r2.le
  have E := mul_le_mul_of_nonneg_right hr P.le
  unfold hCoeff
  constructor <;> nlinarith only [Low,Low2,Up1,Up2,Up3,A,B,D,E,P,r2,r3,r4]

set_option maxHeartbeats 3000000 in
theorem cube_two_large_gap_discriminant {p r k L t a b : ℤ}
    (hk : 64≤ k) (kr : k<r) (rk : 4*r≤ k^2) (pr : p<r) (rp : r<3*p)
    (L0 : 0≤ L) (Lp : L≤ p) (ht : 1≤ t) (ha : 1≤ a)
    (A0 : r*(r-1)*(a-1)=p*k*t+L) (B0 : r*b=p^2*t-L)
    (E : bCoeff r k*t=hCoeff p r L) :
    a^2 < 4*b := by
  have hr : 64≤ r := by omega
  have hp : 0<p := by omega
  have rP : 0<r := by omega
  have kP : 0<k := by omega
  have tP : 0<t := by omega
  have aP : 0<a := by omega
  have rs : 0<r^2 := by positivity
  have f : 0<r^2*k^2 := by positivity
  obtain ⟨bl,bu⟩ := cube_two_B_bounds hr hk rk
  obtain ⟨hl,hu⟩ := cube_two_H_bounds hr hp pr L0 Lp
  have tHi : k^2*t<3*r^3 := by
    have H := mul_lt_mul_of_pos_right bl tP
    have O : 0<r^2*(3*r^3-k^2*t) := by nlinarith only [H,hu,E]
    rcases mul_pos_iff.mp O with H|H <;> linarith
  have tLo : r^3<k^2*t := by
    have H := mul_lt_mul_of_pos_right bu tP
    have P := mul_pos (show 0<(8:ℤ) by decide) (show 0<r^5 by positivity)
    have O : 0<r^2*(k^2*t-r^3) := by nlinarith only [H,hl,E,P]
    rcases mul_pos_iff.mp O with H|H <;> linarith
  have X : r^3<3*p*k*t := by
    have P := mul_lt_mul_of_pos_right (show k<3*p by omega) (show 0<k*t by positivity)
    nlinarith only [P,tLo]
  have Xs : 64*r^2<3*p*k*t := by
    have H := mul_le_mul_of_nonneg_right hr rs.le
    nlinarith only [H,X]
  have kt : 64≤ k*t := by
    have H := mul_le_mul_of_nonneg_right ht kP.le
    linarith only [H,hk]
  have Lb : 64*L≤ p*k*t := by
    have H := mul_le_mul_of_nonneg_left kt hp.le
    linarith only [H,Lp]
  have RR : 63*r^2≤64*(r*(r-1)) := by
    have H := mul_nonneg (show 0≤ r-64 by omega) rP.le
    nlinarith only [H]
  have aBound : 100*r^2*a < 110*(p*k*t) := by
    have H := mul_le_mul_of_nonneg_right RR (show 0≤ a-1 by omega)
    nlinarith only [H,A0,Lb,Xs]
  have bb : 95*p^2*t < 100*(r*b) := by
    have p100 : 20<p := by omega
    have H := mul_lt_mul_of_pos_right p100 hp
    have P := mul_le_mul_of_nonneg_right ht (show 0≤ p^2 by positivity)
    nlinarith only [H,P,B0,Lp]
  have bPos : 0<b := by
    have H : 0<95*p^2*t := by positivity
    have J : 0<r*b := by linarith only [H,bb]
    rcases mul_pos_iff.mp J with U|U <;> linarith
  have s1 : (100*r^2*a)^2 < (110*(p*k*t))^2 := by
    have H := mul_pos (sub_pos.mpr aBound)
      (show 0<110*(p*k*t)+100*r^2*a by positivity)
    nlinarith only [H]
  have s2 := mul_lt_mul_of_pos_right tHi (show 0<12100*p^2*t by positivity)
  have s3 := mul_lt_mul_of_pos_right bb (show 0<400*r^3 by positivity)
  have Z : 0 < r^4*(4*b-a^2) := by
    nlinarith only [s1,s2,s3,(show 0<p^2*t*r^3 by positivity)]
  rcases mul_pos_iff.mp Z with H|H
  · linarith only [H.2]
  · have K : 0<r^4 := by positivity
    linarith only [H.1,K]

end A056777

-- Proof component: A056777CubeTwoGap


namespace A056777

/-- A prime-square divisor of the shifted cube imposes a quadratic lower bound
on the difference between the two bases. Primality is not used in this lemma. -/
theorem shifted_cube_positive_gap {p r : ℤ} (h : p+2≤ r) (pr : 0<r)
    (div : r^2 ∣ p^2*(p-1)-12) :
    r < 3*(r-p)^2+2*(r-p) := by
  let k := r-p
  let A := 3*k^2+2*k
  let C := k^2*(k+1)+12
  change r<A
  have hk : 2≤ k := by dsimp [k]; omega
  have C0 : 0<C := by dsimp [C]; positivity
  have Ac : k+1≤ A := by
    dsimp [A]
    nlinarith [sq_nonneg k]
  have CA : C<(k+1)*A := by
    have H : (k+1)*A-C = 2*(k-2)^3+16*(k-2)^2+42*(k-2)+24 := by
      dsimp [A,C]; ring
    have H0 : 0≤ k-2 := by omega
    have : 0 < 2*(k-2)^3+16*(k-2)^2+42*(k-2)+24 := by positivity
    omega
  by_contra! hA
  have d : r^2 ∣ r*A-C := by
    obtain ⟨t, ht⟩ := div
    refine ⟨t-r+3*k+1, ?_⟩
    dsimp [A,C,k]
    linear_combination ht
  have cp : C<r*A := CA.trans_le (mul_le_mul_of_nonneg_right (Ac.trans hA)
    (by omega))
  have rr : r*A≤ r^2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hA pr.le
  exact (not_le_of_gt (show r*A-C<r^2 by omega))
    (Int.le_of_dvd (show 0<r*A-C by omega) d)

/-- The gap bound improves by a factor of two once the gap is at least five. -/
theorem shifted_cube_positive_gap_strong {p r : ℤ} (h : p+5≤ r) (pr : 0<r)
    (div : r^2 ∣ p^2*(p-1)-12) :
    2*r < 3*(r-p)^2+2*(r-p) := by
  let k := r-p
  let A := 3*k^2+2*k
  let C := k^2*(k+1)+12
  change 2*r<A
  have hk : 5≤ k := by dsimp [k]; omega
  have hA : r<A := shifted_cube_positive_gap (by omega) pr div
  by_contra! h2
  have Ax : 2*(k+1)≤ A := by dsimp [A]; nlinarith [sq_nonneg k]
  have C0 : 0<C := by dsimp [C]; positivity
  have CAr : C<r*A := by
    have H : (k+1)*A-C = 2*(k-2)^3+16*(k-2)^2+42*(k-2)+24 := by
      dsimp [A,C]; ring
    have H0 : 0≤ k-2 := by omega
    have J : 0 < 2*(k-2)^3+16*(k-2)^2+42*(k-2)+24 := by positivity
    exact (show C<(k+1)*A by omega).trans_le
      (mul_le_mul_of_nonneg_right (by omega) (by omega))
  have d : r^2 ∣ r*A-C := by
    obtain ⟨t, ht⟩ := div
    refine ⟨t-r+3*k+1, ?_⟩
    dsimp [A,C,k]
    linear_combination ht
  obtain ⟨v,hv⟩ := d
  have rr : 0<r^2 := by positivity
  have hlt : r*A-C < 2*r^2 := by
    have H := mul_le_mul_of_nonneg_left h2 pr.le
    nlinarith
  have v1 : v=1 := by
    refine le_antisymm ?_ ?_
    · by_contra! H
      have K := mul_le_mul_of_nonneg_left (show 2≤ v by omega) rr.le
      linarith
    · by_contra! H
      have K := mul_nonpos_of_nonneg_of_nonpos rr.le (show v≤0 by omega)
      linarith
  let x := A-r
  have x2 : 2*x≤ A := by dsimp [x]; omega
  have E : x*(A-x)=C := by
    rw [v1, mul_one] at hv
    dsimp [x]
    linear_combination hv
  have lo : 3*k*A-k^2 < 9*C := by
    have H : 9*C-(3*k*A-k^2) = 4*k^2+108 := by dsimp [A,C]; ring
    have J : 0 < 4*k^2+108 := by positivity
    omega
  have hi : 9*C < 3*(k+1)*A-(k+1)^2 := by
    have H : (3*(k+1)*A-(k+1)^2)-9*C = 5*(k-5)^2+54*(k-5)+36 := by
      dsimp [A,C]; ring
    have H0 : 0≤ k-5 := by omega
    have J : 0 < 5*(k-5)^2+54*(k-5)+36 := by positivity
    omega
  by_cases hx : 3*x≤ k
  · have H := mul_nonneg (show 0≤ k-3*x by omega) (show 0≤3*A-k-3*x by omega)
    have J : (k-3*x)*(3*A-k-3*x) = (3*k*A-k^2)-9*C := by linear_combination -9*E
    omega
  · have H := mul_nonneg (show 0≤3*x-(k+1) by omega)
      (show 0≤3*A-3*x-(k+1) by omega)
    have J : (3*x-(k+1))*(3*A-3*x-(k+1)) = 9*C-(3*(k+1)*A-(k+1)^2) := by
      linear_combination 9*E
    omega

theorem shifted_cube_positive_gap_at_least_five {p r : ℕ}
    (hr : r.Prime) (hp3 : 3≤ p) (lower : p<r)
    (pO : p%2=1) (rO : r%2=1)
    (Jplus : (r:ℤ)^2 ∣ (p:ℤ)^2*((p:ℤ)-1)-12) :
    p+5≤ r := by
  by_contra! h
  have H : (r:ℤ)-(p:ℤ)=2 ∨ (r:ℤ)-(p:ℤ)=4 := by omega
  obtain ⟨z,hz⟩ := Jplus
  rcases H with H|H
  · have hp0 : (p:ℤ)=r-2 := by omega
    rw [hp0] at hz
    have K : (r:ℤ) ∣ (24:ℤ) := by
      refine ⟨(r:ℤ)^2-7*(r:ℤ)+16-(r:ℤ)*z,?_⟩
      linear_combination -hz
    have D : r∣ (2^3)*3 := by exact_mod_cast K
    rcases hr.dvd_mul.mp D with D|D
    · have d2 := hr.dvd_of_dvd_pow D
      have L := Nat.le_of_dvd (by decide : 0<2) d2
      omega
    · have L := Nat.le_of_dvd (by decide : 0<3) D
      omega
  · have hp0 : (p:ℤ)=r-4 := by omega
    rw [hp0] at hz
    have K : (r:ℤ) ∣ (92:ℤ) := by
      refine ⟨(r:ℤ)^2-13*(r:ℤ)+56-(r:ℤ)*z,?_⟩
      linear_combination -hz
    have D : r∣ (2^2)*23 := by exact_mod_cast K
    rcases hr.dvd_mul.mp D with D|D
    · have d2 := hr.dvd_of_dvd_pow D
      have L := Nat.le_of_dvd (by decide : 0<2) d2
      omega
    · rcases (Nat.dvd_prime (by decide : Nat.Prime 23)).mp D with J|J
      · omega
      · have rp : r=23 := J
        have pp : p=19 := by omega
        subst r
        subst p
        norm_num at hz
        omega

end A056777

-- Proof component: A056777CubeTwoLargeBase

namespace A056777

set_option maxHeartbeats 1500000 in
private def largeBaseB (p r : ℤ) := r*(r-1)*(r^2-(r+1)*p)-(r^2+r+2)*p*(r-p)
set_option maxHeartbeats 1500000 in
private def largeBaseC (p r : ℤ) := (r^2+r+2)*p+r*(r-1)*(2*r^3+2*r^2+2*r-p)

set_option maxHeartbeats 1500000 in
private theorem largeBaseB_pos {p r : ℤ} (hp : 3≤ p) (hr : 3*p+2≤ r) :
    0<largeBaseB p r := by
  let z := p-3
  let w := r-3*p-2
  have hz : 0≤ z := by dsimp [z]; omega
  have hw : 0≤ w := by dsimp [w]; omega
  have E : largeBaseB p r = 36*z^4 + 60*z^3*w^1 + 519*z^3 + 37*z^2*w^2 + 656*z^2*w^1 + 2810*z^2 + 10*z^1*w^3 + 272*z^1*w^2 + 2395*z^1*w^1 + 6773*z^1 + 1*w^4 + 37*w^3 + 501*w^2 + 2921*w^1 + 6134 := by
    dsimp [z,w,largeBaseB,largeBaseC]
    ring
  rw [E]
  positivity

set_option maxHeartbeats 1500000 in
private theorem largeBaseFive_pos {p r : ℤ} (hp : 3≤ p) (hr : 3*p+2≤ r) :
    0<5*r*largeBaseB p r-largeBaseC p r := by
  let z := p-3
  let w := r-3*p-2
  have hz : 0≤ z := by dsimp [z]; omega
  have hw : 0≤ w := by dsimp [w]; omega
  have E : 5*r*largeBaseB p r-largeBaseC p r = 54*z^5 + 270*z^4*w^1 + 855*z^4 + 315*z^3*w^2 + 3855*z^3*w^1 + 5355*z^3 + 155*z^2*w^3 + 3455*z^2*w^2 + 20715*z^2*w^1 + 16577*z^2 + 35*z^1*w^4 + 1145*z^1*w^3 + 12670*z^1*w^2 + 49695*z^1*w^1 + 25385*z^1 + 3*w^5 + 130*w^4 + 2120*w^3 + 15542*w^2 + 44953*w^1 + 15438 := by
    dsimp [z,w,largeBaseB,largeBaseC]
    ring
  rw [E]
  positivity

set_option maxHeartbeats 1500000 in
private theorem largeBaseResidue_pos {p r : ℤ} (hp : 3≤ p) (hr : 3*p+2≤ r) :
    0<r^2-(p+2)*(r-1)-(5*p^2+5*p+2) := by
  let z := p-3
  let w := r-3*p-2
  have hz : 0≤ z := by dsimp [z]; omega
  have hw : 0≤ w := by dsimp [w]; omega
  have E : r^2-(p+2)*(r-1)-(5*p^2+5*p+2) = 1*z^2 + 5*z^1*w^1 + 6*z^1 + 1*w^2 + 17*w^1 + 9 := by
    dsimp [z,w,largeBaseB,largeBaseC]
    ring
  rw [E]
  positivity
set_option maxHeartbeats 1500000 in
theorem cube_two_large_base_impossible {p q r a b t delta : ℤ}
    (hp : 3≤ p) (hr : 3*p+2≤ r) (ha : 1≤ a) (hb : 1≤ b) (_ht : 1≤ t)
    (hd : -12≤ delta ∧ delta≤12)
    (Q : p+q-1=r^2*t) (D : p*t=(r-1)*(a-1)+b)
    (W : r^3*b=p^2*q+delta)
    (K : q+2*p+1=(r+1)*(a+b+1)+2*r^2*(a+r)) : False := by
  let L := p^2*t-r*b
  have rpos : 0<r := by omega
  have ppos : 0<p := by omega
  have P2 : 9≤ p^2 := by nlinarith only [sq_nonneg (p-3),hp]
  have F : r^2*L=p^2*(p-1)-delta := by dsimp [L]; linear_combination -p^2*Q-W
  have L0 : 0≤ L := by
    by_contra! h
    have H := mul_neg_of_pos_of_neg (show 0<r^2 by positivity) h
    have G := mul_le_mul P2 (show (2:ℤ)≤ p-1 by omega) (by decide : (0:ℤ)≤2) (sq_nonneg p)
    nlinarith only [H,G,F,hd.2]
  have Lp : L≤ p := by
    by_contra! h
    have H := mul_lt_mul_of_pos_left h (show 0<r^2 by positivity)
    have U : p^2+4≤ r^2 := by
      have j := mul_nonneg (show 0≤ r-p-2 by omega) (show 0≤ r+p+2 by omega)
      nlinarith only [j,hp]
    have V := mul_le_mul_of_nonneg_right U ppos.le
    nlinarith only [H,V,hd.1,F,hp,P2]
  have A0 : r*(r-1)*(a-1)=p*(r-p)*t+L := by dsimp [L]; linear_combination -r*D
  have K0 : (r^2-(r+1)*p)*t=(r^2+r+2)*a+2*r^3+r^2+r-p-2 := by
    linear_combination K-Q-(r+1)*D
  have C0 : largeBaseB p r*t=(r^2+r+2)*L+
      r*(r-1)*(2*r^3+2*r^2+2*r-p) := by
    unfold largeBaseB
    linear_combination r*(r-1)*K0+(r^2+r+2)*A0
  have Bpos := largeBaseB_pos hp hr
  have B5 := largeBaseFive_pos hp hr
  have t5 : t≤5*r := by
    by_contra! h
    have Q1 := mul_lt_mul_of_pos_left h Bpos
    have Q2 := mul_le_mul_of_nonneg_left Lp (show 0≤ r^2+r+2 by positivity)
    unfold largeBaseC at B5
    nlinarith only [Q1,Q2,C0,B5]
  have b5 : b≤5*p^2 := by
    by_contra! h
    have Q1 := mul_lt_mul_of_pos_left h rpos
    have Q2 := mul_le_mul_of_nonneg_left t5 (sq_nonneg p)
    dsimp [L] at L0
    nlinarith only [Q1,Q2,L0]
  have a5 : a≤5*p+1 := by
    by_contra! h
    have Q1 := mul_lt_mul_of_pos_left (show 5*p<a-1 by omega) (show 0<r*(r-1) by
      exact mul_pos rpos (by omega))
    have Q2 := mul_le_mul_of_nonneg_left t5 (show 0≤ p*(r-p) by
      exact mul_nonneg ppos.le (by omega))
    have Q3 : 0≤ p*(5*r*(p-1)-1) := by
      apply mul_nonneg ppos.le
      have T := mul_le_mul_of_nonneg_left (show 1≤ p-1 by omega) rpos.le
      nlinarith only [T,rpos]
    nlinarith only [Q1,Q2,Q3,Lp,A0]
  let X := a+b+1+(p+2)*(r-1)
  have V : (r+1)*(a+b+1)-(p+2)=r^2*(t-2*(a+r)) := by linear_combination -K+Q
  have Xd : r^2∣ X := by
    refine ⟨(1-r)*(t-2*(a+r))+(a+b+1),?_⟩
    dsimp [X]
    linear_combination (1-r)*V
  have X0 : 0<X := by
    have H := mul_nonneg (show 0≤ p+2 by omega) (show 0≤ r-1 by omega)
    dsimp [X]
    omega
  have Over := largeBaseResidue_pos hp hr
  have XL : X<r^2 := by dsimp [X]; omega
  have low := Int.le_of_dvd X0 Xd
  omega

end A056777

-- Proof component: A056777CubeTwoOrientation

namespace A056777

set_option maxHeartbeats 1500000 in
theorem shifted_prime_cube_no_larger_prime_square {p r : ℕ} (hp : 3≤ p)
    (hr : r.Prime) (hpr : p+2≤ r) :
    ¬ (r:ℤ)^2 ∣ (p:ℤ)^2*((p:ℤ)-1)+12 := by
  intro hd
  let B := (p:ℤ)^2-3*(p:ℤ)+6
  have E : (p:ℤ)^2*((p:ℤ)-1)+12=((p:ℤ)+2)*B := by unfold B; ring
  rw [E] at hd
  have rpos : (0:ℤ)<r := by exact_mod_cast hr.pos
  by_cases eq : r=p+2
  · have eqI : (r:ℤ)=(p:ℤ)+2 := by exact_mod_cast eq
    rw [←eqI] at hd
    obtain ⟨k,h⟩ := hd
    have H : (r:ℤ)*(B-(r:ℤ)*k)=0 := by linear_combination h
    have D : B=(r:ℤ)*k := sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (ne_of_gt rpos))
    have F : B=(r:ℤ)*((r:ℤ)-7)+16 := by rw [eqI]; unfold B; ring
    have H16 : (r:ℤ)∣16 := ⟨k-((r:ℤ)-7), by linear_combination D-F⟩
    have Hn : r∣ (2:ℕ)^4 := by exact_mod_cast H16
    have H2 : r∣2 := hr.dvd_of_dvd_pow Hn
    have L := Nat.le_of_dvd (by decide : 0<2) H2
    omega
  · have lt : p+2<r := by omega
    have cp : r.Coprime (p+2) := by
      by_contra h
      have D := hr.dvd_iff_not_coprime.mpr h
      exact (not_le_of_gt lt) (Nat.le_of_dvd (by omega) D)
    have cp2 := (Nat.coprime_pow_left_iff (by decide : 0<2) r (p+2)).mpr cp
    have ci : IsCoprime ((r:ℤ)^2) ((p:ℤ)+2) := by
      have C := cp2.isCoprime
      push_cast at C
      exact C
    have bd : (r:ℤ)^2∣ B := ci.dvd_of_dvd_mul_left hd
    have hpI : (3:ℤ)≤ p := by exact_mod_cast hp
    have B0 : 0<B := by unfold B; nlinarith only [sq_nonneg ((p:ℤ)-3),hpI]
    have Bl : B<(r:ℤ)^2 := by
      have D := mul_pos
        (show (0:ℤ)<(r:ℤ)-p by omega)
        (show (0:ℤ)<(r:ℤ)+p by omega)
      unfold B
      nlinarith only [D,hpI]
    exact (not_le_of_gt Bl) (Int.le_of_dvd B0 bd)

end A056777

-- Proof component: A056777CubeTwoUpperGap

namespace A056777
open ArithmeticFunction

set_option maxHeartbeats 3500000 in
theorem cube_two_small_base_order {p q r a b t : ℤ}
    (hp : 3≤ p) (hr : 3≤ r) (ha : 1≤ a) (ht : 1≤ t)
    (Q : p+q-1=r^2*t) (D : p*t=(r-1)*(a-1)+b)
    (K : q+2*p+1=(r+1)*(a+b+1)+2*r^2*(a+r)) : p<r := by
  have E : p*((r+1)*t-1)=r^2*t-(r^2+r+2)*a-2*r^3-r^2-r+2 := by
    linear_combination -K+Q+(r+1)*D
  have AA : 0≤ (r^2+r+2)*a := by positivity
  have H := mul_le_mul_of_nonneg_left (show 1≤ t by omega) (show 0≤ p by omega)
  by_contra! h
  have B := mul_le_mul_of_nonneg_right h (show 0≤ r*t by positivity)
  have PP : 9≤ r^2 := by nlinarith only [sq_nonneg (r-3),hr]
  have PX := mul_nonneg (show 0≤ r by omega) (show 0≤ r^2 by positivity)
  nlinarith only [E,AA,H,B,hr,PP,PX]

set_option maxHeartbeats 3500000 in
theorem square_prime_cube_two_upper_gap {p q r s u : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hu : u.Prime)
    (hp3 : 3≤ p) (hr3 : 3≤ r)
    (pQ : (p^2).Coprime q) (rS : (r^3).Coprime (s*u)) (sU : s.Coprime u)
    (C : (p^2*q).Coprime (r^3*(s*u)))
    (W : p^2*q+12=r^3*(s*u) ∨ r^3*(s*u)+12=p^2*q)
    (T : (p^2*q).totient+r^3*(s*u)=(r^3*(s*u)).totient+p^2*q)
    (Y : (ArithmeticFunction.sigma 1) (p^2*q)+r^3*(s*u)=(ArithmeticFunction.sigma 1) (r^3*(s*u))+p^2*q) :
    p<r ∧ r<3*p ∧ 2*r < 3*(r-p)^2+2*(r-p) ∧ p^2*q+12=r^3*(s*u) := by
  let M := r^3*(s*u)
  let N := p^2*q
  let a := (s:ℤ)+u
  let b := (s:ℤ)*u
  have PM : (M:ℤ)=(r:ℤ)^3*b := by rfl
  have PN : (N:ℤ)=(p:ℤ)^2*q := by rfl
  have Dm : (M:ℤ)-(M.totient:ℤ)=(r:ℤ)^2*(((r:ℤ)-1)*(a-1)+b) := by
    unfold M a b
    rw [Nat.totient_mul rS,Nat.totient_mul sU,Nat.totient_prime_pow hr (by decide),Nat.totient_prime hs,Nat.totient_prime hu]
    norm_num only [Nat.reduceSub]
    push_cast [Nat.cast_sub hr.one_le,Nat.cast_sub hs.one_le,Nat.cast_sub hu.one_le]
    ring
  have Km : (M.totient:ℤ)+((ArithmeticFunction.sigma 1) M:ℤ)-2*(M:ℤ)=((r:ℤ)+1)*(a+b+1)+2*(r:ℤ)^2*(a+r) := by
    unfold M a b
    rw [Nat.totient_mul rS,Nat.totient_mul sU,Nat.totient_prime_pow hr (by decide),Nat.totient_prime hs,Nat.totient_prime hu,
      isMultiplicative_sigma.map_mul_of_coprime rS,isMultiplicative_sigma.map_mul_of_coprime sU,
      sigma_one_apply_prime_pow (i:=3) hr, ← pow_one s, sigma_one_apply_prime_pow hs, ← pow_one u, sigma_one_apply_prime_pow hu]
    norm_num only [Nat.reduceSub,Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add]
    push_cast [Nat.cast_sub hr.one_le,Nat.cast_sub hs.one_le,Nat.cast_sub hu.one_le]
    ring
  have Dn : (N:ℤ)-(N.totient:ℤ)=(p:ℤ)*((p:ℤ)+q-1) := by
    unfold N
    rw [Nat.totient_mul pQ,Nat.totient_prime_pow hp (by decide),Nat.totient_prime hq]
    norm_num only [Nat.reduceSub,pow_one]
    push_cast [Nat.cast_sub hp.one_le,Nat.cast_sub hq.one_le]
    ring
  have Kn : (N.totient:ℤ)+((ArithmeticFunction.sigma 1) N:ℤ)-2*(N:ℤ)=(q:ℤ)+2*(p:ℤ)+1 := by
    unfold N
    rw [Nat.totient_mul pQ,Nat.totient_prime_pow hp (by decide),Nat.totient_prime hq,
      isMultiplicative_sigma.map_mul_of_coprime pQ,sigma_one_apply_prime_pow (i:=2) hp,
      ← pow_one q, sigma_one_apply_prime_pow hq]
    norm_num only [Nat.reduceSub,Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add]
    push_cast [Nat.cast_sub hp.one_le,Nat.cast_sub hq.one_le]
    ring
  have Ti : (N.totient:ℤ)+(M:ℤ)=(M.totient:ℤ)+(N:ℤ) := by exact_mod_cast T
  have Yi : ((ArithmeticFunction.sigma 1) N:ℤ)+(M:ℤ)=((ArithmeticFunction.sigma 1) M:ℤ)+(N:ℤ) := by exact_mod_cast Y
  have D0 : (p:ℤ)*((p:ℤ)+q-1)=(r:ℤ)^2*(((r:ℤ)-1)*(a-1)+b) := by linear_combination -Dn+Dm-Ti
  have K0 : (q:ℤ)+2*(p:ℤ)+1=((r:ℤ)+1)*(a+b+1)+2*(r:ℤ)^2*(a+r) :=
    by linear_combination -Kn+Km+Ti+Yi
  have dp : p∣ N := by unfold N; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  have dr : r^2∣ M := by
    unfold M
    exact dvd_mul_of_dvd_left (pow_dvd_pow r (by decide : (2:ℕ)≤3)) _
  have C0 : (r^2).Coprime p := ((C.of_dvd_left dp).of_dvd_right dr).symm
  have isC : IsCoprime ((r:ℤ)^2) (p:ℤ) := by
    have H := C0.isCoprime
    push_cast at H
    exact H
  have E : (r:ℤ)^2 ∣ (p:ℤ)*((p:ℤ)+q-1) := by rw [D0]; exact dvd_mul_right _ _
  obtain ⟨t,QT⟩ := isC.dvd_of_dvd_mul_left E
  have qpos : 1≤ q := hq.one_le
  have rpos : (0:ℤ)<r := by exact_mod_cast hr.pos
  have r2pos : 0<(r:ℤ)^2 := by positivity
  have Dt : (p:ℤ)*t=((r:ℤ)-1)*(a-1)+b := by
    have H : (r:ℤ)^2*((p:ℤ)*t-(((r:ℤ)-1)*(a-1)+b))=0 := by linear_combination D0-(p:ℤ)*QT
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (ne_of_gt r2pos))
  have t1 : 1≤ t := by
    by_contra! h
    have B := mul_nonpos_of_nonneg_of_nonpos r2pos.le (show t≤0 by omega)
    omega
  have a1 : 1≤ a := by dsimp [a]; have h1 := hs.one_le; have h2 := hu.one_le; omega
  have b1 : 1≤ b := by
    dsimp [b]
    have hsI : (1:ℤ)≤ s := by exact_mod_cast hs.one_le
    have huI : (1:ℤ)≤ u := by exact_mod_cast hu.one_le
    simpa using mul_le_mul hsI huI (by decide : (0:ℤ)≤1) (show (0:ℤ)≤ s by omega)
  have p_lt := cube_two_small_base_order (by exact_mod_cast hp3) (by exact_mod_cast hr3) a1 t1 QT Dt K0
  have lower : p<r := by exact_mod_cast p_lt
  have pO := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have rO := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  have direction : p^2*q+12=r^3*(s*u) := by
    rcases W with H|H
    · exact H
    · exfalso
      have E : (M:ℤ)+12=N := by exact_mod_cast H
      rw [PM,PN] at E
      have J : ((r:ℤ)^2) ∣ (p:ℤ)^2*((p:ℤ)-1)+12 := by
        refine ⟨(p:ℤ)^2*t-(r:ℤ)*b,?_⟩
        linear_combination (p:ℤ)^2*QT+E
      exact shifted_prime_cube_no_larger_prime_square hp3 hr (by omega) J
  have Eplus : (N:ℤ)+12=M := by exact_mod_cast direction
  rw [PM,PN] at Eplus
  have Jplus : (r:ℤ)^2 ∣ (p:ℤ)^2*((p:ℤ)-1)-12 := by
    refine ⟨(p:ℤ)^2*t-(r:ℤ)*b,?_⟩
    linear_combination (p:ℤ)^2*QT-Eplus
  have gr := shifted_cube_positive_gap_at_least_five hr hp3 lower pO rO Jplus
  have G := shifted_cube_positive_gap_strong (p:=p) (r:=r) (by omega) rpos Jplus
  have GN : 2*r < 3*(r-p)^2+2*(r-p) := by
    exact_mod_cast (show 2*(r:ℤ)<3*((r-p:ℕ):ℤ)^2+2*((r-p:ℕ):ℤ) by
      rw [Nat.cast_sub lower.le]
      exact G)
  refine ⟨lower,?_,GN,direction⟩
  by_contra! h
  have rne : r≠3*p := by
    intro eq
    have E : 3∣ r := eq ▸ (dvd_mul_right 3 p)
    rcases (Nat.dvd_prime hr).mp E with h0|h1 <;> omega
  have R : (3:ℤ)*(p:ℤ)+2≤ r := by omega
  have Main (d : ℤ) (bound : -12≤ d ∧ d≤12) (E : (M:ℤ)=(N:ℤ)+d) : False := by
    rw [PM,PN] at E
    exact cube_two_large_base_impossible (by exact_mod_cast hp3) R a1 b1 t1 bound QT Dt E K0
  have E : (N:ℤ)+12=M := by exact_mod_cast direction
  exact Main 12 (by norm_num) E.symm

end A056777

-- Proof component: CubeTwoComplete

namespace A056777
open ArithmeticFunction

set_option maxHeartbeats 3500000 in
theorem square_prime_cube_two_impossible {p q r s u : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hu : u.Prime)
    (hp3 : 3≤ p) (hr3 : 3≤ r)
    (pQ : (p^2).Coprime q) (rS : (r^3).Coprime (s*u)) (sU : s.Coprime u)
    (C : (p^2*q).Coprime (r^3*(s*u)))
    (W : p^2*q+12=r^3*(s*u) ∨ r^3*(s*u)+12=p^2*q)
    (T : (p^2*q).totient+r^3*(s*u)=(r^3*(s*u)).totient+p^2*q)
    (Y : (ArithmeticFunction.sigma 1) (p^2*q)+r^3*(s*u)=(ArithmeticFunction.sigma 1) (r^3*(s*u))+p^2*q) :
    False := by
  let M := r^3*(s*u)
  let N := p^2*q
  let a := (s:ℤ)+u
  let b := (s:ℤ)*u
  have PM : (M:ℤ)=(r:ℤ)^3*b := by rfl
  have PN : (N:ℤ)=(p:ℤ)^2*q := by rfl
  have Dm : (M:ℤ)-(M.totient:ℤ)=(r:ℤ)^2*(((r:ℤ)-1)*(a-1)+b) := by
    unfold M a b
    rw [Nat.totient_mul rS,Nat.totient_mul sU,Nat.totient_prime_pow hr (by decide),Nat.totient_prime hs,Nat.totient_prime hu]
    norm_num only [Nat.reduceSub]
    push_cast [Nat.cast_sub hr.one_le,Nat.cast_sub hs.one_le,Nat.cast_sub hu.one_le]
    ring
  have Km : (M.totient:ℤ)+((ArithmeticFunction.sigma 1) M:ℤ)-2*(M:ℤ)=((r:ℤ)+1)*(a+b+1)+2*(r:ℤ)^2*(a+r) := by
    unfold M a b
    rw [Nat.totient_mul rS,Nat.totient_mul sU,Nat.totient_prime_pow hr (by decide),Nat.totient_prime hs,Nat.totient_prime hu,
      isMultiplicative_sigma.map_mul_of_coprime rS,isMultiplicative_sigma.map_mul_of_coprime sU,
      sigma_one_apply_prime_pow (i:=3) hr, ← pow_one s, sigma_one_apply_prime_pow hs, ← pow_one u, sigma_one_apply_prime_pow hu]
    norm_num only [Nat.reduceSub,Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add]
    push_cast [Nat.cast_sub hr.one_le,Nat.cast_sub hs.one_le,Nat.cast_sub hu.one_le]
    ring
  have Dn : (N:ℤ)-(N.totient:ℤ)=(p:ℤ)*((p:ℤ)+q-1) := by
    unfold N
    rw [Nat.totient_mul pQ,Nat.totient_prime_pow hp (by decide),Nat.totient_prime hq]
    norm_num only [Nat.reduceSub,pow_one]
    push_cast [Nat.cast_sub hp.one_le,Nat.cast_sub hq.one_le]
    ring
  have Kn : (N.totient:ℤ)+((ArithmeticFunction.sigma 1) N:ℤ)-2*(N:ℤ)=(q:ℤ)+2*(p:ℤ)+1 := by
    unfold N
    rw [Nat.totient_mul pQ,Nat.totient_prime_pow hp (by decide),Nat.totient_prime hq,
      isMultiplicative_sigma.map_mul_of_coprime pQ,sigma_one_apply_prime_pow (i:=2) hp,
      ← pow_one q, sigma_one_apply_prime_pow hq]
    norm_num only [Nat.reduceSub,Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add]
    push_cast [Nat.cast_sub hp.one_le,Nat.cast_sub hq.one_le]
    ring
  have Ti : (N.totient:ℤ)+(M:ℤ)=(M.totient:ℤ)+(N:ℤ) := by exact_mod_cast T
  have Yi : ((ArithmeticFunction.sigma 1) N:ℤ)+(M:ℤ)=((ArithmeticFunction.sigma 1) M:ℤ)+(N:ℤ) := by exact_mod_cast Y
  have D0 : (p:ℤ)*((p:ℤ)+q-1)=(r:ℤ)^2*(((r:ℤ)-1)*(a-1)+b) := by linear_combination -Dn+Dm-Ti
  have K0 : (q:ℤ)+2*(p:ℤ)+1=((r:ℤ)+1)*(a+b+1)+2*(r:ℤ)^2*(a+r) :=
    by linear_combination -Kn+Km+Ti+Yi
  have dp : p∣ N := by unfold N; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  have dr : r^2∣ M := by
    unfold M
    exact dvd_mul_of_dvd_left (pow_dvd_pow r (by decide : (2:ℕ)≤3)) _
  have C0 : (r^2).Coprime p := ((C.of_dvd_left dp).of_dvd_right dr).symm
  have isC : IsCoprime ((r:ℤ)^2) (p:ℤ) := by
    have H := C0.isCoprime
    push_cast at H
    exact H
  have E : (r:ℤ)^2 ∣ (p:ℤ)*((p:ℤ)+q-1) := by rw [D0]; exact dvd_mul_right _ _
  obtain ⟨t,QT⟩ := isC.dvd_of_dvd_mul_left E
  have qpos : 1≤ q := hq.one_le
  have rpos : (0:ℤ)<r := by exact_mod_cast hr.pos
  have r2pos : 0<(r:ℤ)^2 := by positivity
  have Dt : (p:ℤ)*t=((r:ℤ)-1)*(a-1)+b := by
    have H : (r:ℤ)^2*((p:ℤ)*t-(((r:ℤ)-1)*(a-1)+b))=0 := by linear_combination D0-(p:ℤ)*QT
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (ne_of_gt r2pos))
  have t1 : 1≤ t := by
    by_contra! h
    have B := mul_nonpos_of_nonneg_of_nonpos r2pos.le (show t≤0 by omega)
    omega
  have a1 : 1≤ a := by dsimp [a]; have h1 := hs.one_le; have h2 := hu.one_le; omega
  have b1 : 1≤ b := by
    dsimp [b]
    have hsI : (1:ℤ)≤ s := by exact_mod_cast hs.one_le
    have huI : (1:ℤ)≤ u := by exact_mod_cast hu.one_le
    simpa using mul_le_mul hsI huI (by decide : (0:ℤ)≤1) (show (0:ℤ)≤ s by omega)
  obtain ⟨lower, upper, _, direction⟩ :=
    square_prime_cube_two_upper_gap hp hq hr hs hu hp3 hr3 pQ rS sU C W T Y
  have Eplus : (N:ℤ)+12=M := by exact_mod_cast direction
  rw [PM,PN] at Eplus
  have Jplus : (r:ℤ)^2 ∣ (p:ℤ)^2*((p:ℤ)-1)-12 := by
    refine ⟨(p:ℤ)^2*t-(r:ℤ)*b,?_⟩
    linear_combination (p:ℤ)^2*QT-Eplus
  have pO := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have rO := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  let k := (r:ℤ)-p
  have kBig : 64≤ k := by
    by_contra! h
    let j := r-p
    have jLo : 0<j := by dsimp [j]; omega
    have jHi : j<64 := by dsimp [j]; dsimp [k] at h; omega
    have je : Even j := by
      rw [Nat.even_iff]
      dsimp [j]; omega
    apply (shifted_cube_below_sixty_four jHi jLo je) r hr (by dsimp [j]; omega)
    unfold shifted
    have eql : (r:ℤ)-(j:ℤ)=(p:ℤ) := by dsimp [j]; rw [Nat.cast_sub lower.le]; ring
    rw [eql]
    exact Jplus
  have r4k : 4*(r:ℤ)≤ k^2 := by
    have H := shifted_cube_13_band (p:=p) (r:=r) (by dsimp [k] at kBig; omega) rpos Jplus
    have G := mul_nonneg (show 0≤ k-8 by omega) (show 0≤ k by omega)
    change 13*(r:ℤ)<3*k^2+2*k at H
    nlinarith only [H,G]
  let L := (p:ℤ)^2*t-(r:ℤ)*b
  have F : (r:ℤ)^2*L=(p:ℤ)^2*((p:ℤ)-1)-12 := by
    dsimp [L]; linear_combination -(p:ℤ)^2*QT+Eplus
  have ppos : (0:ℤ)<p := by omega
  have hpSq : 9≤ (p:ℤ)^2 := by nlinarith [sq_nonneg ((p:ℤ)-3)]
  have L0 : 0≤ L := by
    by_contra! h
    have H := mul_neg_of_pos_of_neg r2pos h
    have G := mul_le_mul hpSq (show (2:ℤ)≤ (p:ℤ)-1 by omega) (by decide : (0:ℤ)≤2)
      (sq_nonneg (p:ℤ))
    nlinarith only [H,G,F]
  have Lp : L≤ (p:ℤ) := by
    by_contra! h
    have H := mul_lt_mul_of_pos_left h r2pos
    have U : (p:ℤ)^2≤ (r:ℤ)^2 := by
      have j := mul_nonneg (show 0≤ (r:ℤ)-p by omega) (show 0≤ (r:ℤ)+p by omega)
      nlinarith only [j]
    have V := mul_le_mul_of_nonneg_right U ppos.le
    nlinarith only [H,V,F,hpSq]
  have A0 : (r:ℤ)*((r:ℤ)-1)*(a-1)=(p:ℤ)*k*t+L := by
    dsimp [L,k]; linear_combination -(r:ℤ)*Dt
  have B0 : (r:ℤ)*b=(p:ℤ)^2*t-L := by dsimp [L]; ring
  have K1 : ((r:ℤ)^2-((r:ℤ)+1)*p)*t=
      ((r:ℤ)^2+r+2)*a+2*(r:ℤ)^3+(r:ℤ)^2+r-p-2 := by
    linear_combination K0-QT-((r:ℤ)+1)*Dt
  have E : bCoeff r k*t=hCoeff p r L := by
    unfold bCoeff hCoeff
    dsimp [k]
    linear_combination ((r:ℤ)*((r:ℤ)-1))*K1+((r:ℤ)^2+r+2)*A0
  have impossible := cube_two_large_gap_discriminant kBig (by dsimp [k]; omega) r4k
      (by omega) (by omega) L0 Lp t1 a1 A0 B0 E
  dsimp [a,b] at impossible
  nlinarith only [impossible,sq_nonneg ((s:ℤ)-u)]

end A056777

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H3_R1.H1 := by
  intro p q m hp hq hop _hoq hpq _hLen hmOdd _hnSq hGap hPhi hSig hCo _hPow _hCommon hShape
  obtain ⟨r,s,t,hr,hs,ht,hrs,hrt,hst,rfl⟩ := hShape
  have hp3 : 3≤ p := by have := hp.two_le; have := Nat.odd_iff.mp hop; omega
  have hor : Odd r := by
    have h := (Nat.odd_mul.mp (Nat.odd_mul.mp hmOdd).1).1
    have hh : Odd ((r*r)*r) := by simpa [pow_succ] using h
    exact (Nat.odd_mul.mp hh).2
  have hr3 : 3≤ r := by have := hr.two_le; have := Nat.odd_iff.mp hor; omega
  have pc := ((Nat.coprime_primes hp hq).2 hpq).pow_left 2
  have rc : (r^3).Coprime (s*t) :=
    (((Nat.coprime_primes hr hs).2 hrs).mul_right ((Nat.coprime_primes hr ht).2 hrt)).pow_left 3
  exact A056777.square_prime_cube_two_impossible hp hq hr hs ht hp3 hr3 pc rc
    ((Nat.coprime_primes hs ht).2 hst)
    (by simpa only [mul_assoc] using hCo) (by simpa only [mul_assoc] using hGap)
    (by simpa only [mul_assoc] using hPhi) (by simpa only [mul_assoc] using hSig)
