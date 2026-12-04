import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-! Exclude the even cases, the odd cube cases and the odd reverse square-times-prime case in the long three-factor branch. Separate the two remaining odd orientations. -/

-- Credit: @NikitaSergeev07

section
namespace A056777
open ArithmeticFunction

private theorem EulerPop {s : Finset ℕ}
    (h : ∀ r∈s, (1:ℚ)≤ r) :
    let A := ∏ r∈s, (1+(r:ℚ)⁻¹)
    let B := ∏ r∈s, (1-(r:ℚ)⁻¹)
    0≤ B ∧ B≤ A ∧ 2≤ A+B := by
  induction s using Finset.induction_on with
  | empty => norm_num
  | @insert a s an ih =>
    obtain ⟨hb, hab, hs⟩ := ih (fun r hr => h r (Finset.mem_insert_of_mem hr))
    have ap : 0≤(a:ℚ)⁻¹ := by positivity
    have au := inv_le_one_of_one_le₀ (h a (Finset.mem_insert_self _ _))
    dsimp
    rw [Finset.prod_insert an,Finset.prod_insert an]
    have hb' := mul_nonneg (sub_nonneg.mpr au) hb
    have P := mul_nonneg ap (show 0≤(∏ r∈s, (1+(r:ℚ)⁻¹))+(∏ r∈s, (1-(r:ℚ)⁻¹)) by linarith)
    have Q := mul_nonneg ap (sub_nonneg.mpr hab)
    exact ⟨hb', by nlinarith only [P,hab], by nlinarith only [Q,hs]⟩

private theorem sigmaPairBound {m : ℕ} (hm : 0< m) :
    (m:ℚ)*(∏ r∈m.primeFactors, (1+(r:ℚ)⁻¹))≤((ArithmeticFunction.sigma 1) m:ℚ) := by
  have E := Nat.prod_factorization_pow_eq_self hm.ne'
  change (∏ r ∈ m.primeFactors,r^(m.factorization r))=m at E
  have F : (∏ r ∈ m.primeFactors, (r:ℚ)^(m.factorization r))=(m:ℚ) := by exact_mod_cast E
  have S := ArithmeticFunction.IsMultiplicative.multiplicative_factorization (ArithmeticFunction.sigma 1) isMultiplicative_sigma hm.ne'
  change (ArithmeticFunction.sigma 1) m=∏ r ∈ m.primeFactors, (ArithmeticFunction.sigma 1) (r^(m.factorization r)) at S
  have SQ : ((ArithmeticFunction.sigma 1) m:ℚ)=∏ r ∈ m.primeFactors, ((ArithmeticFunction.sigma 1) (r^(m.factorization r)):ℚ) := by exact_mod_cast S
  rw [SQ,←F,←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro r hr
    positivity
  · intro r hr
    have pr := Nat.prime_of_mem_primeFactors hr
    have hpos : 0< m.factorization r := by
      exact Nat.pos_of_ne_zero (by simpa [Nat.support_factorization] using (Finsupp.mem_support_iff.mp
        (show r∈m.factorization.support by simpa [Nat.support_factorization] using hr)))
    obtain ⟨e,he⟩ : ∃ e, m.factorization r=e+1 := ⟨m.factorization r-1,by omega⟩
    rw [he,sigma_one_apply_prime_pow pr,Finset.sum_range_succ,Finset.sum_range_succ]
    have rp : (r:ℚ)≠0 := by exact_mod_cast pr.ne_zero
    have I : (r:ℚ)^(e+1)*(1+(r:ℚ)⁻¹)=(r:ℚ)^(e+1)+(r:ℚ)^e := by rw [pow_succ]; field_simp <;> ring
    rw [I]
    push_cast
    linarith only [show (0:ℚ)≤(∑ i∈Finset.range e, (r:ℚ)^i) by positivity]

theorem pair_gap_moment {m r s : ℕ} (hm : 0< m)
    (rr : r∈m.primeFactors) (ss : s∈m.primeFactors) (rs : r≠s) :
    2*(m:ℚ)≤(r:ℚ)*s*(((ArithmeticFunction.sigma 1) m:ℚ)+(m.totient:ℚ)-2*m) := by
  let R := (r:ℚ)
  let S := (s:ℚ)
  let u := m.primeFactors.erase r |>.erase s
  have rr' : r∉m.primeFactors.erase r := by simp
  have ss' : s∈m.primeFactors.erase r := Finset.mem_erase.mpr ⟨rs.symm,ss⟩
  have sn : s∉u := by simp [u]
  have F : m.primeFactors=insert r (insert s u) := by
    conv_lhs => rw [← Finset.insert_erase rr, ← Finset.insert_erase ss']
  obtain ⟨b0,ba,h⟩ := EulerPop (s:=u) (fun t ht => by
    have hh := (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht))
    exact_mod_cast (Nat.prime_of_mem_primeFactors hh).one_le)
  let A := ∏ t∈u, (1+(t:ℚ)⁻¹)
  let B := ∏ t∈u, (1-(t:ℚ)⁻¹)
  change 0≤ B at b0
  change B≤ A at ba
  change 2≤ A+B at h
  have Sg := sigmaPairBound hm
  have Tg := (Nat.totient_eq_mul_prod_factors m : (m.totient:ℚ)=_)
  rw [F,Finset.prod_insert (by simpa only [u, Finset.insert_erase ss'] using rr'),Finset.prod_insert sn] at Sg Tg
  change (m:ℚ)*((1+R⁻¹)*((1+S⁻¹)*A))≤_ at Sg
  change (m.totient:ℚ)=(m:ℚ)*((1-R⁻¹)*((1-S⁻¹)*B)) at Tg
  have rp : 0< R := by dsimp [R]; exact_mod_cast Nat.pos_of_mem_primeFactors rr
  have sp : 0< S := by dsimp [S]; exact_mod_cast Nat.pos_of_mem_primeFactors ss
  have G := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Sg (mul_nonneg rp.le sp.le)) (show (0:ℚ)≤ 1 by decide)
  rw [one_mul,one_mul] at G
  have J := congrArg (fun z : ℚ => R*S*z) Tg
  have plus : R*S*((m:ℚ)*((1+R⁻¹)*((1+S⁻¹)*A)))=(m:ℚ)*(R+1)*(S+1)*A := by
    field_simp [rp.ne',sp.ne'] <;> ring
  have minus : R*S*((m:ℚ)*((1-R⁻¹)*((1-S⁻¹)*B)))=(m:ℚ)*(R-1)*(S-1)*B := by
    field_simp [rp.ne',sp.ne'] <;> ring
  rw [plus] at G
  change R*S*(m.totient:ℚ)=_ at J
  rw [minus] at J
  have L := mul_nonneg (show (0:ℚ)≤ m by positivity) (mul_nonneg (by positivity : 0≤ R*S+1) (sub_nonneg.mpr h))
  have V := mul_nonneg (show (0:ℚ)≤ m by positivity) (mul_nonneg (by positivity : 0≤ R+S) (sub_nonneg.mpr ba))
  change 2*(m:ℚ)≤ R*S*(((ArithmeticFunction.sigma 1) m:ℚ)+(m.totient:ℚ)-2*m)
  nlinarith only [G,J,L,V]

end A056777
end

section
namespace A056777

private theorem factor_recip_between {m r : ℕ} (hr : r∈m.primeFactors) :
    0≤ 1-(r:ℚ)⁻¹ ∧ 1-(r:ℚ)⁻¹≤ 1 := by
  have P := (Nat.prime_of_mem_primeFactors hr).two_le
  have Q : (1:ℚ)≤ r := by exact_mod_cast (show 1≤ r by omega)
  constructor
  · exact sub_nonneg.mpr (inv_le_one_of_one_le₀ Q)
  · exact sub_le_self _ (by positivity)

theorem prime_dvd_totient_deficit_bound {m r : ℕ} (hm : 0< m) (hr : r∈m.primeFactors) :
    (m:ℤ)≤ r*((m:ℤ)-(m.totient:ℤ)) := by
  have P : 0<(r:ℚ) := by exact_mod_cast Nat.pos_of_mem_primeFactors hr
  have D : ∏ p ∈ m.primeFactors, (1-(p:ℚ)⁻¹) ≤ 1-(r:ℚ)⁻¹ := by
    rw [← Finset.insert_erase hr, Finset.prod_insert (by simp : r∉m.primeFactors.erase r)]
    refine mul_le_of_le_one_right (factor_recip_between hr).1 ?_
    apply Finset.prod_le_one
    · intro p hp
      exact (factor_recip_between (Finset.mem_of_mem_erase hp)).1
    · intro p hp
      exact (factor_recip_between (Finset.mem_of_mem_erase hp)).2
  have J := mul_le_mul_of_nonneg_left D (show 0≤(m:ℚ) by positivity)
  rw [← Nat.totient_eq_mul_prod_factors] at J
  have H := mul_le_mul_of_nonneg_left J P.le
  have E : (r:ℚ)*(r:ℚ)⁻¹=1 := mul_inv_cancel₀ (ne_of_gt P)
  have L : (m:ℚ)≤ r*((m:ℚ)-(m.totient:ℚ)) := by nlinarith only [H, congrArg (fun x : ℚ => x*m) E]
  exact_mod_cast L

private theorem lower_bound_list_product {q : ℕ} (l : List ℕ)
    (H : ∀ p∈l, q≤ p) : q^l.length≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.length_cons,List.prod_cons,pow_succ']
    exact Nat.mul_le_mul (H p (by simp)) (ih (fun r hr => H r (by simp [hr])))

set_option maxHeartbeats 3000000 in
theorem odd_prime_power_short_partner {p m a : ℕ}
    (hp : p.Prime) (p5 : 5≤ p) (a2 : 2≤ a) (mo : Odd m)
    (mass : (p:ℤ)*((p:ℤ)^a)-12≤ m ∧ (m:ℤ)≤(p:ℤ)*((p:ℤ)^a)+12)
    (deficit : (m:ℤ)-(m.totient:ℤ)≤(p:ℤ)^a+6) :
    m.primeFactorsList.length≤ a+1 := by
  let P := (p:ℤ)^a
  change (p:ℤ)*P-12≤ m ∧ (m:ℤ)≤(p:ℤ)*P+12 at mass
  change (m:ℤ)-(m.totient:ℤ)≤ P+6 at deficit
  have pp : (0:ℤ)< p := by exact_mod_cast hp.pos
  have pI : (5:ℤ)≤ p := by exact_mod_cast p5
  have P2 : (p:ℤ)^2≤ P := by dsimp [P]; exact_mod_cast (Nat.pow_le_pow_right hp.pos a2)
  have PP : (25:ℤ)≤ P := by
    have H : (25:ℤ)≤(p:ℤ)^2 := by nlinarith only [sq_nonneg ((p:ℤ)-5),pI]
    exact H.trans P2
  have P0 : 0< P := by omega
  have pP : 125≤(p:ℤ)*P := by
    have H := mul_le_mul pI PP (by decide : (0:ℤ)≤ 25) pp.le
    linarith
  have mP : 0< m := by omega
  have Q : ∀ r∈m.primeFactorsList, p≤ r := by
    intro r hr
    by_contra! h
    have hr' : r∈m.primeFactors := Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hr
    have rd := Nat.dvd_of_mem_primeFactors hr'
    have ro : r%2=1 := by
      by_contra! z
      have rr : 2∣r := by omega
      have A := rr.trans rd
      have B := Nat.odd_iff.mp mo
      omega
    have po := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have R : (r:ℤ)≤(p:ℤ)-2 := by omega
    have R0 : (0:ℤ)≤ r := Nat.cast_nonneg r
    have A := prime_dvd_totient_deficit_bound mP hr'
    have B := mul_le_mul_of_nonneg_left deficit R0
    have C := mul_le_mul_of_nonneg_right R (show 0≤ P+6 by positivity)
    have E := mul_pos pp (show 0<(p:ℤ)-3 by omega)
    nlinarith only [A,B,C,E,mass.1,P2]
  by_contra! h
  have L := lower_bound_list_product m.primeFactorsList Q
  rw [Nat.prod_primeFactorsList (by omega)] at L
  have D : p^(a+2)≤ m := (Nat.pow_le_pow_right hp.pos (show a+2≤ m.primeFactorsList.length by omega)).trans L
  have D' : (p:ℤ)^(a+2)≤ m := by exact_mod_cast D
  rw [pow_add] at D'
  change P*(p:ℤ)^2≤ m at D'
  have B := mul_le_mul_of_nonneg_right (show (2:ℤ)≤ p by omega)
    (show 0≤(p:ℤ)*P by positivity)
  nlinarith only [D',mass.2,pP,B]

theorem odd_prime_cube_short_partner {p m : ℕ}
    (hp : p.Prime) (p5 : 5≤ p) (mo : Odd m)
    (mass : (p:ℤ)^3-12≤ m ∧ (m:ℤ)≤(p:ℤ)^3+12)
    (deficit : (m:ℤ)-(m.totient:ℤ)≤(p:ℤ)^2+6) :
    m.primeFactorsList.length≤ 3 := by
  apply odd_prime_power_short_partner hp p5 (by decide : 2≤ 2) mo _ deficit
  simpa only [pow_succ' (p:ℤ) 2] using mass

end A056777
end

section
namespace A056777
open ArithmeticFunction

private theorem list_lower {r : ℕ} {l : List ℕ}
    (h : ∀ s∈l, r≤ s) : r^l.length≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons,List.prod_cons,pow_succ']
    exact Nat.mul_le_mul (h a (by simp)) (ih (fun s hs => h s (by simp [hs])))

theorem triple_support_six_moment {m : ℕ} (hm : 0< m)
    (card : 3≤ m.primeFactors.card) (many : 6≤ m.primeFactorsList.length) :
    4*(m:ℚ)^3≤((m:ℚ)-(m.totient:ℚ))^2*
      (((ArithmeticFunction.sigma 1) m:ℚ)+(m.totient:ℚ)-2*m)^2 := by
  classical
  let f := m.primeFactors
  have fn : f.Nonempty := Finset.card_pos.mp (by dsimp [f]; omega)
  let r := f.min' fn
  have rr : r∈f := Finset.min'_mem f fn
  have f2 : 2≤(f.erase r).card := by rw [Finset.card_erase_of_mem rr]; dsimp [f]; omega
  have f2n : (f.erase r).Nonempty := Finset.card_pos.mp (by omega)
  let s := (f.erase r).min' f2n
  have ss' : s∈f.erase r := Finset.min'_mem (f.erase r) f2n
  have sr := (Finset.mem_erase.mp ss').1
  have ss := (Finset.mem_erase.mp ss').2
  have f3n : ((f.erase r).erase s).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem ss']; omega)
  obtain ⟨t,tt'⟩ := f3n
  have ts := (Finset.mem_erase.mp tt').1
  have tt'' := (Finset.mem_erase.mp tt').2
  have tt := (Finset.mem_erase.mp tt'').2
  have st : s≤ t := Finset.min'_le _ _ tt''
  let l := m.primeFactorsList
  have sl : s∈l := Nat.mem_primeFactors_iff_mem_primeFactorsList.mp ss
  have tl : t∈l := Nat.mem_primeFactors_iff_mem_primeFactorsList.mp tt
  have tl' : t∈l.erase s := by
    exact (List.mem_erase_of_ne ts).mpr tl
  let k := (l.erase s).erase t
  have len : 4≤ k.length := by
    have H := List.length_erase_add_one sl
    have J := List.length_erase_add_one tl'
    dsimp [k,l] at *
    omega
  have prod : m=s*t*k.prod := by
    have H := (List.perm_cons_erase sl).prod_eq
    have J := (List.perm_cons_erase tl').prod_eq
    dsimp [l] at H
    rw [Nat.prod_primeFactorsList hm.ne'] at H
    rw [List.prod_cons] at J
    change m=s*(l.erase s).prod at H
    rw [H,J,←Nat.mul_assoc]
  have low : r^4≤ k.prod := (Nat.pow_le_pow_right (Nat.pos_of_mem_primeFactors rr) len).trans
    (list_lower (fun x hx => by
      have hh := List.mem_of_mem_erase (List.mem_of_mem_erase hx)
      exact Finset.min'_le f x (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hh)))
  have massN : (r*s)^2*r^2≤ m := by
    calc
      (r*s)^2*r^2 = (s*s)*r^4 := by ring
      _ ≤ (s*t)*k.prod := Nat.mul_le_mul (Nat.mul_le_mul_left s st) low
      _ = m := prod.symm
  let M := (m:ℚ)
  let R := (r:ℚ)
  let S := (s:ℚ)
  let D := (m:ℚ)-(m.totient:ℚ)
  let K := ((ArithmeticFunction.sigma 1) m:ℚ)+(m.totient:ℚ)-2*m
  have M0 : 0< M := by dsimp [M]; exact_mod_cast hm
  have R0 : 0< R := by dsimp [R]; exact_mod_cast Nat.pos_of_mem_primeFactors rr
  have S0 : 0< S := by dsimp [S]; exact_mod_cast Nat.pos_of_mem_primeFactors ss
  have D0 : 0≤ D := by dsimp [D]; exact sub_nonneg.mpr (by exact_mod_cast Nat.totient_le m)
  have pd := prime_dvd_totient_deficit_bound hm rr
  have pdQ : M≤ R*D := by dsimp [M,R,D]; exact_mod_cast pd
  have pair : 2*M≤ R*S*K := pair_gap_moment hm rr ss sr.symm
  have K0 : 0≤ K := by
    have P := (mul_pos R0 S0)
    by_contra! h
    linarith only [mul_neg_of_pos_of_neg P h,pair,M0]
  have pair2 := pow_le_pow_left₀ (show 0≤ 2*M by positivity) pair 2
  have def2 := pow_le_pow_left₀ M0.le pdQ 2
  have massQ : (R*S)^2*R^2≤ M := by dsimp [M,R,S]; exact_mod_cast massN
  -- Group the common cancellation explicitly so the algebra is transparent.
  have BB : (2*M)^2*M^2≤ M*(D^2*K^2) := calc
    _ ≤ (R*S*K)^2*(R*D)^2 := mul_le_mul pair2 def2 (by positivity) (by positivity)
    _ = ((R*S)^2*R^2)*(D^2*K^2) := by ring
    _ ≤ M*(D^2*K^2) := mul_le_mul_of_nonneg_right massQ (by positivity)
  have H : M*(4*M^3)≤ M*(D^2*K^2) := by
    convert BB using 1 <;> ring
  exact le_of_mul_le_mul_left H M0

end A056777
end

section
namespace A056777

private def mixPlus (l : List (ℚ × ℚ)) := (l.map (fun v => 1+v.1+v.2*v.1^2)).prod
private def mixMinus (l : List (ℚ × ℚ)) := (l.map (fun v => 1-v.1)).prod
private def mixS (l : List (ℚ × ℚ)) := (l.map Prod.fst).sum
private def mixT (l : List (ℚ × ℚ)) := (l.map (fun v => (1-v.2)*v.1^2)).sum

theorem mixed_factor_moments (l : List (ℚ × ℚ))
    (h : ∀ v∈l, 0≤ v.1 ∧ v.1≤ 1 ∧ 0≤ v.2) :
    1≤ mixPlus l ∧ 0≤ mixMinus l ∧ mixMinus l≤ 1 ∧ 0≤ mixS l ∧
    2*mixS l≤ mixPlus l-mixMinus l ∧ 2≤ mixPlus l+mixMinus l ∧
    2+(mixS l)^2-mixT l≤ mixPlus l+mixMinus l := by
  induction l with
  | nil => norm_num [mixPlus,mixMinus,mixS,mixT]
  | cons v l ih =>
    obtain ⟨x,b⟩ := v
    obtain ⟨x0,x1,b0⟩ := h (x,b) (by simp)
    change 0≤ x at x0
    change x≤ 1 at x1
    change 0≤ b at b0
    obtain ⟨a1,c0,c1,s0,ac,two,total⟩ := ih (fun v hv => h v (by simp [hv]))
    let A := mixPlus l
    let C := mixMinus l
    let S := mixS l
    let T := mixT l
    change 1≤ A at a1
    change 0≤ C at c0
    change C≤ 1 at c1
    change 0≤ S at s0
    change 2*S≤ A-C at ac
    change 2≤ A+C at two
    change 2+S^2-T≤ A+C at total
    change 1≤(1+x+b*x^2)*A ∧ 0≤(1-x)*C ∧ (1-x)*C≤ 1 ∧ 0≤ x+S ∧
      2*(x+S)≤(1+x+b*x^2)*A-(1-x)*C ∧ 2≤(1+x+b*x^2)*A+(1-x)*C ∧
      2+(x+S)^2-((1-b)*x^2+T)≤(1+x+b*x^2)*A+(1-x)*C
    have H1 := mul_nonneg (show 0≤ x+b*x^2 by positivity) (show 0≤ A by linarith)
    have H2 := mul_nonneg (sub_nonneg.mpr x1) c0
    have H3 := mul_nonneg x0 c0
    have J1 := mul_le_mul_of_nonneg_left ac x0
    have J2 := mul_le_mul_of_nonneg_left a1 (show 0≤ b*x^2 by positivity)
    have J3 := mul_le_mul_of_nonneg_left two x0
    have J4 := mul_nonneg (show 0≤ b*x^2 by positivity) (show 0≤ A by linarith)
    refine ⟨?_,H2,?_,add_nonneg x0 s0,?_,?_,?_⟩
    · nlinarith only [H1,a1]
    · nlinarith only [H3,c1]
    · nlinarith only [ac,J3,J4]
    · nlinarith only [two,J1,J4,s0,x0,mul_nonneg s0 x0]
    · nlinarith only [total,J1,J2]

theorem mixed_deficit_redundancy (l : List (ℚ × ℚ)) (a : ℚ) (a0 : 0≤ a)
    (h : ∀ v∈l, 0≤ v.1 ∧ v.1≤ 1 ∧ v.1≤ a) :
    let d := 1-mixMinus l
    0≤ d ∧ d≤ 1 ∧ d≤ mixS l ∧ (2+a)*(mixS l-d)≥ d*(d-a) := by
  induction l with
  | nil => norm_num [mixMinus,mixS]
  | cons v l ih =>
    obtain ⟨x,b⟩ := v
    obtain ⟨x0,x1,xa⟩ := h (x,b) (by simp)
    change 0≤ x at x0
    change x≤ 1 at x1
    change x≤ a at xa
    obtain ⟨d0,d1,ds,old⟩ := ih (fun v hv => h v (by simp [hv]))
    let d := 1-mixMinus l
    let s := mixS l
    change 0≤ d at d0
    change d≤ 1 at d1
    change d≤ s at ds
    change d*(d-a)≤(2+a)*(s-d) at old
    have E : 1-mixMinus ((x,b)::l) = d+x*(1-d) := by change 1-(1-x)*mixMinus l = d+x*(1-d); dsimp [d]; ring
    dsimp only
    rw [E]
    change 0≤ d+x*(1-d) ∧ d+x*(1-d)≤ 1 ∧ d+x*(1-d)≤ x+s ∧
      (d+x*(1-d))*(d+x*(1-d)-a)≤(2+a)*(x+s-(d+x*(1-d)))
    have T := mul_nonneg x0 (sub_nonneg.mpr d1)
    have U := mul_nonneg (sub_nonneg.mpr x1) (sub_nonneg.mpr d1)
    have V := mul_nonneg x0 d0
    have W := mul_nonneg (sub_nonneg.mpr xa) x0
    have S1 : 0≤ d+x*(1-d) := by linarith
    have S2 : d+x*(1-d)≤ d+x := by nlinarith only [V]
    have SQ := pow_le_pow_left₀ S1 S2 2
    exact ⟨S1,by nlinarith only [U],by linarith only [ds,S2],by nlinarith only [SQ,old,W]⟩

theorem mixed_normalized_moment_bound (l : List (ℚ × ℚ)) (a : ℚ) (a0 : 0≤ a)
    (h : ∀ v∈l, 0≤ v.1 ∧ v.1≤ 1 ∧ 0≤ v.2 ∧ v.1≤ a) :
    let d := 1-mixMinus l
    (2+a)*(mixPlus l+mixMinus l-2+mixT l-d^2)≥ 2*d^2*(d-a) := by
  obtain ⟨_,_,_,_,_,_,AB⟩ := mixed_factor_moments l (fun v hv =>
    have H := h v hv
    ⟨H.1,H.2.1,H.2.2.1⟩)
  obtain ⟨d0,_,ds,B⟩ := mixed_deficit_redundancy l a a0 (fun v hv =>
    have H := h v hv
    ⟨H.1,H.2.1,H.2.2.2⟩)
  let d := 1-mixMinus l
  let s := mixS l
  change 0≤ d at d0
  change d≤ s at ds
  change d*(d-a)≤(2+a)*(s-d) at B
  change (2*d^2*(d-a))≤(2+a)*(mixPlus l+mixMinus l-2+mixT l-d^2)
  have L := mul_le_mul_of_nonneg_left B (show 0≤ 2*d by positivity)
  have J := mul_nonneg (show 0≤ 2+a by linarith) (sq_nonneg (s-d))
  have K := mul_le_mul_of_nonneg_left AB (show 0≤ 2+a by linarith)
  change (2+a)*(2+s^2-mixT l)≤_ at K
  nlinarith only [L,J,K]

end A056777
end

section
namespace A056777
open ArithmeticFunction
private theorem geometric_three_terms {r e : ℕ} (hr : r.Prime) (e2 : 2≤ e) :
    (r:ℚ)^e * (1+(r:ℚ)⁻¹+((r:ℚ)⁻¹)^2) ≤ ((ArithmeticFunction.sigma 1) (r^e):ℚ) := by
  obtain ⟨a,E⟩ : ∃ a : ℕ, e=a+2 := ⟨e-2,by omega⟩
  subst e
  have H : ((ArithmeticFunction.sigma 1) (r^(a+2))) =
      (∑ i ∈ Finset.range a, r^i)+r^a+r^(a+1)+r^(a+2) := by
    rw [sigma_one_apply_prime_pow hr]
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
  have NL : r^(a+2)+r^(a+1)+r^a ≤ (ArithmeticFunction.sigma 1) (r^(a+2)) := by omega
  have NL' : (r:ℚ)^(a+2)+(r:ℚ)^(a+1)+(r:ℚ)^a ≤ ((ArithmeticFunction.sigma 1) (r^(a+2)):ℚ) := by
    exact_mod_cast NL
  have r0 : (r:ℚ)≠0 := by exact_mod_cast hr.ne_zero
  have Eq : (r:ℚ)^(a+2)*(1+(r:ℚ)⁻¹+((r:ℚ)⁻¹)^2)
      =(r:ℚ)^(a+2)+(r:ℚ)^(a+1)+(r:ℚ)^a := by
    rw [pow_succ (r:ℚ) (a+1),pow_succ (r:ℚ) a]
    field_simp <;> ring
  exact Eq.le.trans NL'

private theorem geometric_two_terms {r e : ℕ} (hr : r.Prime) (e1 : 0< e) :
    (r:ℚ)^e * (1+(r:ℚ)⁻¹) ≤ ((ArithmeticFunction.sigma 1) (r^e):ℚ) := by
  obtain ⟨a,E⟩ : ∃ a : ℕ, e=a+1 := ⟨e-1,by omega⟩
  subst e
  rw [sigma_one_apply_prime_pow hr,Finset.sum_range_succ,Finset.sum_range_succ]
  have rp : (r:ℚ)≠0 := by exact_mod_cast hr.ne_zero
  have I : (r:ℚ)^(a+1)*(1+(r:ℚ)⁻¹)=(r:ℚ)^(a+1)+(r:ℚ)^a := by rw [pow_succ]; field_simp
  rw [I]
  push_cast
  linarith only [show (0:ℚ)≤(∑ i∈Finset.range a, (r:ℚ)^i) by positivity]

private def singletonMoment (m : ℕ) : ℚ :=
  ∑ r∈m.primeFactors, if m.factorization r=1 then ((r:ℚ)⁻¹)^2 else 0

private def normDeficit (m : ℕ) : ℚ := 1-(m.totient:ℚ)/m
private def normGap (m : ℕ) : ℚ := ((ArithmeticFunction.sigma 1) m:ℚ)/m+(m.totient:ℚ)/m-2

set_option maxHeartbeats 4000000 in
theorem arithmetic_mixed_moment {m : ℕ} {a : ℚ} (hm : 0< m) (a0 : 0≤ a)
    (cap : ∀ r∈m.primeFactors, (r:ℚ)⁻¹≤ a) :
    (2+a)*(normGap m+singletonMoment m-(normDeficit m)^2)≥
      2*(normDeficit m)^2*(normDeficit m-a) := by
  let c : ℕ → ℚ := fun r => if 2≤ m.factorization r then 1 else 0
  let l := m.primeFactors.toList.map (fun r : ℕ => ((r:ℚ)⁻¹,c r))
  have small : ∀ v∈l, 0≤ v.1 ∧ v.1≤ 1 ∧ 0≤ v.2 ∧ v.1≤ a := by
    intro v hv
    obtain ⟨r,rr,rfl⟩ := List.mem_map.mp hv
    have rr' := Finset.mem_toList.mp rr
    have P := (Nat.prime_of_mem_primeFactors rr').one_le
    have C : 0≤ c r := by dsimp [c]; split <;> norm_num
    exact ⟨by positivity,inv_le_one_of_one_le₀ (by exact_mod_cast P),C,cap r rr'⟩
  have m0 : 0<(m:ℚ) := by exact_mod_cast hm
  have factpos {r : ℕ} (hr : r∈m.primeFactors) : 0< m.factorization r := by
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
      (show r∈m.factorization.support by simpa [Nat.support_factorization] using hr))
  have phiEq : (m.totient:ℚ)=(m:ℚ)*mixMinus l := by
    have H : mixMinus l=∏ r ∈ m.primeFactors, (1-(r:ℚ)⁻¹) := by
      simp [mixMinus,l,List.map_map,Function.comp_def,Finset.prod_map_toList]
    rw [H,Nat.totient_eq_mul_prod_factors]
  have D : normDeficit m=1-mixMinus l := by
    unfold normDeficit
    nth_rw 1 [phiEq]
    field_simp <;> ring
  have E := Nat.prod_factorization_pow_eq_self hm.ne'
  change (∏ r ∈ m.primeFactors,r^(m.factorization r))=m at E
  have F : (∏ r ∈ m.primeFactors, (r:ℚ)^(m.factorization r))=(m:ℚ) := by exact_mod_cast E
  have S := ArithmeticFunction.IsMultiplicative.multiplicative_factorization (ArithmeticFunction.sigma 1) isMultiplicative_sigma hm.ne'
  change (ArithmeticFunction.sigma 1) m=∏ r ∈ m.primeFactors, (ArithmeticFunction.sigma 1) (r^(m.factorization r)) at S
  have SQ : ((ArithmeticFunction.sigma 1) m:ℚ)=∏ r ∈ m.primeFactors, ((ArithmeticFunction.sigma 1) (r^(m.factorization r)):ℚ) := by exact_mod_cast S
  have plusEq : mixPlus l=∏ r∈m.primeFactors,(1+(r:ℚ)⁻¹+c r*((r:ℚ)⁻¹)^2) := by
    simp [mixPlus,l,List.map_map,Function.comp_def,Finset.prod_map_toList]
  have sig : (m:ℚ)*mixPlus l≤((ArithmeticFunction.sigma 1) m:ℚ) := by
    rw [plusEq,SQ,←F,←Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    · intro r hr
      have C : 0≤ c r := by dsimp [c]; split <;> norm_num
      positivity
    · intro r hr
      by_cases W : 2≤ m.factorization r
      · simpa [c,W] using geometric_three_terms (Nat.prime_of_mem_primeFactors hr) W
      · simpa [c,W] using geometric_two_terms (Nat.prime_of_mem_primeFactors hr) (factpos hr)
  have plusBound := (le_div_iff₀ m0).mpr (by linarith only [sig] :
    mixPlus l*(m:ℚ)≤((ArithmeticFunction.sigma 1) m:ℚ))
  have phiDiv : (m.totient:ℚ)/m=mixMinus l := by
    apply (div_eq_iff m0.ne').2
    simpa [mul_comm] using phiEq
  have gapBound : mixPlus l+mixMinus l-2≤ normGap m := by unfold normGap; rw [phiDiv]; linarith
  have TEq : mixT l=singletonMoment m := by
    have H : mixT l=∑ r∈m.primeFactors,(1-c r)*((r:ℚ)⁻¹)^2 := by
      simp [mixT,l,List.map_map,Function.comp_def,Finset.sum_map_toList]
    rw [H,singletonMoment]
    apply Finset.sum_congr rfl
    intro r hr
    by_cases U : 2≤ m.factorization r
    · have V : m.factorization r≠1 := by omega
      simp [c,U,V]
    · have J := factpos hr
      have V : m.factorization r=1 := by omega
      simp [c,U,V]
  have H := mixed_normalized_moment_bound l a a0 small
  dsimp only at H
  rw [TEq,←D] at H
  have W := mul_le_mul_of_nonneg_left gapBound (show 0≤ 2+a by linarith)
  nlinarith only [H,W]

end A056777
end

section
namespace A056777

private theorem threshold_algebra {P d g t : ℚ} (p5 : 5≤ P) (dl : P⁻¹≤ d)
    (H : (2+(P+2)⁻¹)*(g+t-d^2)≥ 2*d^2*(d-(P+2)⁻¹))
    (near : g-d^2<(1/7:ℚ)*(P⁻¹)^4) :
    (P⁻¹)^4< t := by
  let h := P⁻¹
  let a := (P+2)⁻¹
  have P0 : 0< P := by linarith
  have P2 : 0< P+2 := by linarith
  have h0 : 0< h := by dsimp [h]; positivity
  have a0 : 0< a := by dsimp [a]; positivity
  have hP : h*P=1 := inv_mul_cancel₀ P0.ne'
  have aP : a*(P+2)=1 := inv_mul_cancel₀ P2.ne'
  have a2 : a≤ 1/2 := by
    have I := mul_le_mul_of_nonneg_left (show 2≤ P+2 by linarith) a0.le
    linarith only [I,aP]
  have ah : (5/7:ℚ)*h≤ a := by
    have I := mul_le_mul_of_nonneg_left (show 5*(P+2)≤ 7*P by linarith) h0.le
    have E : ((5/7:ℚ)*h)*(P+2)≤ a*(P+2) := by nlinarith only [I,hP,aP]
    exact le_of_mul_le_mul_right E P2
  have J := congrArg (fun z : ℚ => z*h) aP
  have K := congrArg (fun z : ℚ => z*a) hP
  have diff : h-a=2*a*h := by nlinarith only [J,K]
  have Hdiff : (10/7:ℚ)*h^2≤ d-a := by
    have I := mul_le_mul_of_nonneg_right ah (show 0≤ 2*h by positivity)
    change h≤ d at dl
    nlinarith only [I,diff,dl]
  have d2 : h^2≤ d^2 := pow_le_pow_left₀ h0.le dl 2
  have RHS : (20/7:ℚ)*h^4≤ 2*d^2*(d-a) := by
    have I := mul_le_mul d2 Hdiff (by positivity) (show 0≤ d^2 by positivity)
    nlinarith only [I]
  change (2+a)*(g+t-d^2)≥ 2*d^2*(d-a) at H
  have G0 : 0≤ g+t-d^2 := by
    by_contra! hneg
    have I := mul_neg_of_pos_of_neg (show 0< 2+a by positivity) hneg
    have J : 0≤(20/7:ℚ)*h^4 := by positivity
    linarith only [I,J,H,RHS]
  have I := mul_le_mul_of_nonneg_right (show 2+a≤ 5/2 by linarith) G0
  linarith only [RHS,H,I,near]

theorem singleton_moment_required {m : ℕ} {P : ℚ} (hm : 0< m) (p5 : 5≤ P)
    (cap : ∀ r∈m.primeFactors, P+2≤(r:ℚ))
    (dl : P⁻¹≤ normDeficit m)
    (near : normGap m-(normDeficit m)^2<(1/7:ℚ)*(P⁻¹)^4) :
    (P⁻¹)^4< singletonMoment m := by
  have a0 : 0≤(P+2)⁻¹ := inv_nonneg.mpr (by linarith)
  have A {r : ℕ} (hr : r∈m.primeFactors) : (r:ℚ)⁻¹≤(P+2)⁻¹ := by
    exact inv_anti₀ (by linarith) (cap r hr)
  exact threshold_algebra p5 dl (arithmetic_mixed_moment hm a0 (fun _ => A)) near


theorem square_endpoint_norm_window {P Q M D K : ℚ}
    (p5 : 5≤ P) (pq : P≤ Q)
    (low : (P+2)^6≤ M) (high : M≤ P^2*Q+12)
    (Dd : P*(P+Q-1)-6≤ D) (Kd : K≤ Q+2*P+5) :
    P⁻¹≤ D/M ∧ K/M-(D/M)^2<(1/7:ℚ)*(P⁻¹)^4 := by
  let N := P^2*Q
  let B := P*(P+Q-1)
  let u := B/N
  have P0 : 0< P := by linarith
  have Q0 : 0< Q := by linarith
  have N0 : 0< N := by dsimp [N]; positivity
  have M0 : 0< M := lt_of_lt_of_le (by positivity) low
  have Q5 : 5≤ Q := p5.trans pq
  have B0 : 0≤ B := by dsimp [B]; exact mul_nonneg P0.le (by linarith)
  have U0 : 0≤ u := div_nonneg B0 N0.le
  have UN : u*N=B := div_mul_cancel₀ _ N0.ne'
  have P2 : 25≤ P^2 := by nlinarith only [p5,sq_nonneg (P-5)]
  have Ulead : u*P*Q=P+Q-1 := by
    exact (mul_left_cancel₀ P0.ne' (by dsimp [N,B] at UN; linarith only [UN]))
  have Pu : u*P≤ 2 := by
    have H : (u*P)*Q≤ 2*Q := by nlinarith only [Ulead,pq]
    exact le_of_mul_le_mul_right H Q0
  have U : u≤ 2/5 := by
    have H := mul_le_mul_of_nonneg_left p5 U0
    linarith only [H,Pu]
  have DH : P⁻¹≤ D/M := by
    have W := mul_le_mul_of_nonneg_left Dd P0.le
    have V := mul_le_mul (show (19:ℚ)≤ P^2-6 by linarith only [P2]) (show (4:ℚ)≤ P-1 by linarith only [p5]) (by decide : (0:ℚ)≤ 4) (by linarith only [P2] : 0≤ P^2-6)
    have E : N+12≤ P*D := by dsimp [N,B] at *; nlinarith only [W,V,P2]
    have I : P⁻¹*M≤ D := by
      have F := mul_le_mul_of_nonneg_left (high.trans E) (inv_nonneg.mpr P0.le)
      rwa [←mul_assoc,inv_mul_cancel₀ P0.ne',one_mul] at F
    exact (le_div_iff₀ M0).mpr I
  have Original : u^2*N=Q+2*P-2+(P-1)^2/Q := by
    have J := congrArg (fun z : ℚ => z^2) Ulead
    apply (mul_right_cancel₀ Q0.ne')
    dsimp [N]
    have A : (P-1)^2/Q*Q=(P-1)^2 := div_mul_cancel₀ _ Q0.ne'
    calc
      _ = (u*P*Q)^2 := by ring
      _ = (P+Q-1)^2 := J
      _ = _ := by linear_combination -A
  have Dsq : B^2-12*B≤ D^2 := by
    have W := mul_le_mul_of_nonneg_left Dd (show 0≤ 2*B by positivity)
    dsimp [B] at W ⊢
    nlinarith only [W,sq_nonneg (D-P*(P+Q-1))]
  have Keq : (u^2*N-12*u^2-12*u)*(N+12)≤ B^2-12*B := by
    have J := congrArg (fun z : ℚ => z^2) UN
    have I := add_nonneg (sq_nonneg u) U0
    nlinarith only [J,UN,I]
  have Ubound : u^2*N-12*u^2-12*u≤ D^2/M := by
    have I : u^2*N-12*u^2-12*u≤ D^2/(N+12) :=
      (le_div_iff₀ (by positivity : 0< N+12)).mpr (Keq.trans Dsq)
    exact I.trans (div_le_div_of_nonneg_left (sq_nonneg D) M0 high)
  have L : K-D^2/M≤ 14 := by
    have Bq : 0≤(P-1)^2/Q := by positivity
    have U2 := pow_le_pow_left₀ U0 U 2
    nlinarith only [Ubound,Kd,Original,Bq,U,U2]
  have V65 : 0≤(P+2)^6-P^4*(P^2+12*P+60) := by
    have E : (P+2)^6-P^4*(P^2+12*P+60)
      =160*P^3+240*P^2+192*P+64 := by ring
    rw [E]
    positivity
  have LHP : 98*P^4< M := by
    have I := mul_pos (show 0< P^2+12*P+60-98 by linarith only [P2,p5])
      (show 0< P^4 by positivity)
    nlinarith only [I,V65,low]
  have HM : 14/M<(1/7:ℚ)*(P⁻¹)^4 := by
    rw [inv_pow]
    have W : 14/M < 1/(7*P^4) := (div_lt_div_iff₀ M0 (by positivity)).mpr (by linarith only [LHP])
    convert W using 1
    ring
  refine ⟨DH,?_⟩
  have Y : K/M-(D/M)^2 = (K-D^2/M)/M := by field_simp [M0.ne']
  rw [Y]
  exact ((div_le_div_iff_of_pos_right M0).mpr L).trans_lt HM

end A056777
end

section
namespace A056777
open ArithmeticFunction

private theorem broad_skew {P Q M D K : ℚ} (p5 : 5≤ P) (q5 : 5≤ Q)
    (lo : P^2*Q-12≤ M) (D0 : 0≤ D) (K0 : 0≤ K)
    (Dmax : D≤ P*(P+Q-1)+6) (Kmax : K≤ Q+2*P+5)
    (H : 4*M^3≤ D^2*K^2) :
    P< Q ∧ P^2< 2*Q := by
  let X := max P Q
  have P0 : 0< P := by linarith
  have Q0 : 0< Q := by linarith
  have PX : P≤ X := le_max_left _ _
  have QX : Q≤ X := le_max_right _ _
  have X5 : 5≤ X := p5.trans PX
  have X0 : 0< X := by linarith
  have P2 : 25≤ P^2 := by nlinarith only [sq_nonneg (P-5),p5]
  have PQ : 125≤ P^2*Q := by
    have I := mul_le_mul P2 q5 (by norm_num : (0:ℚ)≤ 5) (show 0≤ P^2 by positivity)
    norm_num at I
    exact I
  have MM : (9/10:ℚ)*(P^2*Q)≤ M := by linarith only [lo,PQ]
  have C := pow_le_pow_left₀ (show 0≤(9/10:ℚ)*(P^2*Q) by positivity) MM 3
  have DB : D≤(9/4:ℚ)*P*X := by
    have J := mul_le_mul_of_nonneg_left (show P+Q-1≤ 2*X-1 by linarith only [PX,QX]) P0.le
    have K := mul_le_mul p5 X5 (by norm_num : (0:ℚ)≤ 5) P0.le
    nlinarith only [J,K,Dmax,p5]
  have KB : K≤ 4*X := by linarith only [PX,QX,X5,Kmax]
  have D2 := pow_le_pow_left₀ D0 DB 2
  have K2 := pow_le_pow_left₀ K0 KB 2
  have U := H.trans (mul_le_mul D2 K2 (by positivity) (by positivity))
  have A : (729/250:ℚ)*P^6*Q^3≤ 81*P^2*X^4 := by
    have J := (mul_le_mul_of_nonneg_left C (show (0:ℚ)≤ 4 by decide)).trans U
    nlinarith only [J]
  have B : P^4*Q^3< 28*X^4 := by
    have I : P^2*((729/250:ℚ)*(P^4*Q^3))≤ P^2*(81*X^4) := by
      convert A using 1 <;> ring
    have J := le_of_mul_le_mul_left I (show 0< P^2 by positivity)
    have J' := mul_pos (show (0:ℚ)< 729/250*28-81 by norm_num) (show 0< X^4 by positivity)
    nlinarith only [J,J']
  have LT : P< Q := by
    by_contra! h
    rw [show X=P from max_eq_left h] at B
    have J := lt_of_mul_lt_mul_left (show P^4*Q^3< P^4*28 by linarith only [B]) (show 0≤ P^4 by positivity)
    have J' := pow_le_pow_left₀ (show (0:ℚ)≤ 5 by decide) q5 3
    norm_num at J'
    linarith only [J,J']
  refine ⟨LT,?_⟩
  rw [show X=Q from max_eq_right LT.le] at B
  have J : (P^4)*Q^3 < (28*Q)*Q^3 := by linarith only [B]
  have J' := lt_of_mul_lt_mul_right J (show 0≤ Q^3 by positivity)
  have I := mul_nonneg (show 0≤ P^2-14 by linarith only [P2]) (sq_nonneg P)
  nlinarith only [J',I]

private theorem mixed_list_lower {l : List ℕ} {a : ℕ} (H : ∀ b∈l, a≤ b) :
    a^l.length≤ l.prod := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.length_cons,List.prod_cons,pow_succ']
    exact Nat.mul_le_mul (H b (by simp)) (ih (fun c hc => H c (by simp [hc])))

theorem square_endpoint_mixed_sector {p q m : ℕ}
    (hp : p.Prime) (p5 : 5≤ p) (q5 : 5≤ q) (hm : 0< m) (odd : Odd m)
    (cop : (p^2*q).Coprime m) (card : 3≤ m.primeFactors.card) (many : 6≤ m.primeFactorsList.length)
    (lo : (p:ℚ)^2*q-12≤ m) (hi : (m:ℚ)≤(p:ℚ)^2*q+12)
    (Dwin : (p:ℚ)*((p:ℚ)+q-1)-6≤(m:ℚ)-(m.totient:ℚ) ∧
       (m:ℚ)-(m.totient:ℚ)≤(p:ℚ)*((p:ℚ)+q-1)+6)
    (Kwin : ((ArithmeticFunction.sigma 1) m:ℚ)+(m.totient:ℚ)-2*m≤(q:ℚ)+2*p+5) :
    p^4< q ∧ (∀ r∈m.primeFactors, p+2≤ r) ∧ ((p:ℚ)⁻¹)^4< singletonMoment m := by
  let P := (p:ℚ)
  let Q := (q:ℚ)
  let M := (m:ℚ)
  let D := (m:ℚ)-(m.totient:ℚ)
  let K := ((ArithmeticFunction.sigma 1) m:ℚ)+(m.totient:ℚ)-2*m
  have P5 : 5≤ P := by dsimp [P]; exact_mod_cast p5
  have Q5 : 5≤ Q := by dsimp [Q]; exact_mod_cast q5
  have M0 : 0< M := by dsimp [M]; exact_mod_cast hm
  have D0 : 0≤ D := by dsimp [D]; exact sub_nonneg.mpr (by exact_mod_cast Nat.totient_le m)
  have K0 : 0≤ K := by
    have HE : m.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r,rr⟩ := HE
    have E : 2≤(m.primeFactors.erase r).card := by rw [Finset.card_erase_of_mem rr]; omega
    obtain ⟨s,ss⟩ := Finset.card_pos.mp (show 0<(m.primeFactors.erase r).card by omega)
    have pair := pair_gap_moment hm rr (Finset.mem_erase.mp ss).2 (Finset.mem_erase.mp ss).1.symm
    change 2*M≤(r:ℚ)*s*K at pair
    by_contra! Kn
    linarith only [M0,pair,mul_nonpos_of_nonneg_of_nonpos (show (0:ℚ)≤(r:ℚ)*s by positivity) Kn.le]
  have ⟨pQ,q2⟩ := broad_skew P5 Q5 lo D0 K0 Dwin.2 Kwin (triple_support_six_moment hm card many)
  have all : ∀ r∈m.primeFactors, p+2≤ r := by
    intro r rr
    have rp := Nat.prime_of_mem_primeFactors rr
    have rd := Nat.dvd_of_mem_primeFactors rr
    have rn : r≠p := by
      intro A
      subst r
      have U : p∣p^2*q := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
      have V := (Nat.dvd_gcd U rd).trans (show (p^2*q).gcd m∣1 by
        have E : (p^2*q).gcd m=1 := cop
        rw [E])
      exact hp.ne_one (Nat.dvd_one.mp V)
    have r2 : r≠2 := by
      intro A
      have E := Nat.odd_iff.mp odd
      subst r
      omega
    have ro := Nat.odd_iff.mp (rp.odd_of_ne_two r2)
    have po := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    by_contra! h
    have HN : r+2≤ p := by omega
    have HZ : (r:ℚ)+2≤ P := by dsimp [P]; exact_mod_cast HN
    have H : (r:ℚ)≤ P-2 := by linarith only [HZ]
    have bound := prime_dvd_totient_deficit_bound hm rr
    have br : M≤(r:ℚ)*D := by dsimp [M,D]; exact_mod_cast bound
    have B := mul_le_mul_of_nonneg_right H D0
    have C := mul_le_mul_of_nonneg_left (show D≤ P*(P+Q-1)+6 from Dwin.2) (show 0≤ P-2 by linarith)
    have E := mul_pos (show 0< 2*Q-P^2 by linarith only [q2]) (show 0< P by linarith)
    have F := mul_nonneg (show 0≤ 3*P-8 by linarith) (show 0≤ P by linarith)
    have Hlo : P^2*Q-12≤ M := lo
    nlinarith only [Hlo,br,B,C,E,F]
  have mlarge : (p+2)^6≤ m := by
    have H := mixed_list_lower (a:=p+2) (l:=m.primeFactorsList) (fun r hr =>
      all r (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hr))
    rw [Nat.prod_primeFactorsList hm.ne'] at H
    exact (Nat.pow_le_pow_right (by omega) many).trans H
  have mQ : (P+2)^6≤ M := by dsimp [P,M]; exact_mod_cast mlarge
  obtain ⟨dl,near⟩ := square_endpoint_norm_window P5 pQ.le mQ hi Dwin.1 Kwin
  have dE : normDeficit m=D/M := by unfold normDeficit D M; field_simp [M0.ne']
  have kE : normGap m=K/M := by unfold normGap K M; field_simp [M0.ne']
  have qhuge : p^4< q := by
    by_contra! h
    have H : Q≤ P^4 := by dsimp [Q,P]; exact_mod_cast h
    have J := mul_le_mul_of_nonneg_left H (sq_nonneg P)
    have ih : M≤ P^2*Q+12 := hi
    have E : 12<(P+2)^6-P^6 := by
      have W : (P+2)^6-P^6=12*P^5+60*P^4+160*P^3+240*P^2+192*P+64 := by ring
      rw [W]
      have W' : 0≤ 12*P^5+60*P^4+160*P^3+240*P^2+192*P := by positivity
      linarith only [W']
    nlinarith only [J,ih,mQ,E]
  refine ⟨qhuge,all,?_⟩
  apply singleton_moment_required hm P5
  · intro r hr
    dsimp [P]
    exact_mod_cast all r hr
  · rwa [dE]
  · rwa [dE,kE]


theorem square_endpoint_both_modes_mixed_sector {p q m : ℕ} {δ τ σ : ℚ}
    (hp : p.Prime) (hq : q.Prime) (p5 : 5≤ p) (q5 : 5≤ q) (hm : 0< m) (odd : Odd m)
    (pq : (p^2).Coprime q) (cop : (p^2*q).Coprime m)
    (card : 3≤ m.primeFactors.card) (many : 6≤ m.primeFactorsList.length)
    (G : (m:ℚ)=(p:ℚ)^2*q+δ)
    (T : (m.totient:ℚ)=((p^2*q).totient:ℚ)+τ)
    (Y : ((ArithmeticFunction.sigma 1) m:ℚ)=((ArithmeticFunction.sigma 1) (p^2*q):ℚ)+σ)
    (mode : (δ=12 ∧ τ=12 ∧ σ=12) ∨ (δ=-12 ∧ τ=-12 ∧ σ=-12) ∨
      (δ=6 ∧ τ=12 ∧ σ=4) ∨ (δ=-6 ∧ τ=-12 ∧ σ=-4)) :
    p^4< q ∧ (∀ r∈m.primeFactors, p+2≤ r) ∧ ((p:ℚ)⁻¹)^4< singletonMoment m := by
  let P := (p:ℚ)
  let Q := (q:ℚ)
  have TN : ((p^2*q).totient:ℚ)=P*(P-1)*(Q-1) := by
    unfold P Q
    rw [Nat.totient_mul pq,Nat.totient_prime_pow hp (by decide),Nat.totient_prime hq]
    norm_num only [Nat.reduceSub,pow_one]
    push_cast [Nat.cast_sub hp.one_le,Nat.cast_sub hq.one_le] <;> ring
  have sq : (ArithmeticFunction.sigma 1) q=q+1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using (sigma_one_apply_prime_pow (i:=1) hq)
  have SN : ((ArithmeticFunction.sigma 1) (p^2*q):ℚ)=(P^2+P+1)*(Q+1) := by
    unfold P Q
    rw [isMultiplicative_sigma.map_mul_of_coprime pq,sigma_one_apply_prime_pow (i:=2) hp,sq]
    norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add]
    push_cast
    ring
  change (m:ℚ)=P^2*Q+δ at G
  have ⟨dl,du,tl,tu,ku⟩ : -12≤δ ∧ δ≤ 12 ∧ -6≤δ-τ ∧ δ-τ≤ 6 ∧ τ+σ-2*δ≤ 4 := by
    rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> norm_num
  have lo : P^2*Q-12≤ m := by linarith only [G,dl]
  have hi : (m:ℚ)≤ P^2*Q+12 := by linarith only [G,du]
  have D : (m:ℚ)-(m.totient:ℚ)=P*(P+Q-1)+(δ-τ) := by rw [T,TN,G]; ring
  have K : ((ArithmeticFunction.sigma 1) m:ℚ)+(m.totient:ℚ)-2*m=Q+2*P+1+(τ+σ-2*δ) := by
    rw [Y,SN,T,TN,G]; ring
  exact square_endpoint_mixed_sector hp p5 q5 hm odd cop card many lo hi
    ⟨by linarith only [D,tl],by linarith only [D,tu]⟩ (by linarith only [K,ku])

theorem singleton_exists_of_moment {m : ℕ} {P : ℚ}
    (H : (P⁻¹)^4< singletonMoment m) :
    ∃ r∈m.primeFactors, m.factorization r=1 := by
  by_contra! h
  have Z : singletonMoment m=0 := by
    unfold singletonMoment
    apply Finset.sum_eq_zero
    intro r hr
    simp [h r hr]
  rw [Z] at H
  exact (not_lt_of_ge (by positivity : 0≤(P⁻¹)^4)) H

theorem unique_singleton_small_of_moment {m r : ℕ} {P : ℚ} (P0 : 0< P)
    (rr : r∈m.primeFactors) (fr : m.factorization r=1)
    (unique : ∀ s∈m.primeFactors, m.factorization s=1 → s=r)
    (H : (P⁻¹)^4< singletonMoment m) :
    (r:ℚ)< P^2 := by
  classical
  have Z : singletonMoment m=((r:ℚ)⁻¹)^2 := by
    unfold singletonMoment
    rw [Finset.sum_eq_single_of_mem r rr]
    · simp [fr]
    · intro s hs hn
      have W : m.factorization s≠1 := fun ht => hn (unique s hs ht)
      simp [W]
  rw [Z] at H
  by_contra! C
  have E := inv_anti₀ (show 0< P^2 by positivity) C
  have W := pow_le_pow_left₀ (show (0:ℚ)≤(r:ℚ)⁻¹ by positivity) E 2
  rw [←inv_pow P 2] at W
  rw [←pow_mul] at W
  norm_num at W
  rw [←inv_pow P 4, ←inv_pow (r:ℚ) 2] at W
  exact (not_lt_of_ge W) H

end A056777
end

section
namespace A056777
open ArithmeticFunction

private theorem telescoping_sigma {r : ℕ} (hr : r.Prime) (e : ℕ) :
    ((r:ℚ)-1)*((ArithmeticFunction.sigma 1) (r^e):ℚ)+1=(r:ℚ)^(e+1) := by
  rw [sigma_one_apply_prime_pow hr]
  push_cast
  induction e with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ,pow_succ]
    linear_combination ih

private theorem local_product_identity {r e : ℕ} (hr : r.Prime) (he : 0< e) :
    (r:ℚ)^e * (1-(r:ℚ)⁻¹) * ((ArithmeticFunction.sigma 1) (r^e):ℚ) =
      ((r:ℚ)^e)^2 * (1-((r:ℚ)⁻¹)^(e+1)) := by
  obtain ⟨a,E⟩ : ∃ a : ℕ, e=a+1 := ⟨e-1,by omega⟩
  subst e
  have r0 : (r:ℚ)≠0 := by exact_mod_cast hr.ne_zero
  have T := telescoping_sigma hr (a+1)
  have L : (r:ℚ)^(a+1)*(1-(r:ℚ)⁻¹)=(r:ℚ)^a*((r:ℚ)-1) := by
    rw [pow_succ]; field_simp
  have H : ((r:ℚ)^(a+1))^2*(1-((r:ℚ)⁻¹)^(a+1+1))=(r:ℚ)^a*((r:ℚ)^(a+1+1)-1) := by
    rw [inv_pow,_root_.pow_succ (r:ℚ) (a+1),_root_.pow_succ (r:ℚ) a]
    field_simp [r0] <;> ring
  rw [L,H]
  linear_combination (r:ℚ)^a*T

theorem totient_sigma_euler_product {m : ℕ} (hm : 0< m) :
    (m.totient:ℚ)*((ArithmeticFunction.sigma 1) m:ℚ)=
      (m:ℚ)^2*(∏ r∈m.primeFactors, (1-((r:ℚ)⁻¹)^(m.factorization r+1))) := by
  have E := Nat.prod_factorization_pow_eq_self hm.ne'
  change (∏ r ∈ m.primeFactors,r^(m.factorization r))=m at E
  have F : (∏ r ∈ m.primeFactors, (r:ℚ)^(m.factorization r))=(m:ℚ) := by exact_mod_cast E
  have S := ArithmeticFunction.IsMultiplicative.multiplicative_factorization (ArithmeticFunction.sigma 1) isMultiplicative_sigma hm.ne'
  change (ArithmeticFunction.sigma 1) m=∏ r ∈ m.primeFactors, (ArithmeticFunction.sigma 1) (r^(m.factorization r)) at S
  have SQ : ((ArithmeticFunction.sigma 1) m:ℚ)=∏ r ∈ m.primeFactors, ((ArithmeticFunction.sigma 1) (r^(m.factorization r)):ℚ) := by exact_mod_cast S
  rw [Nat.totient_eq_mul_prod_factors,SQ,←F,pow_two,←Finset.prod_mul_distrib,
    ←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro r hr
  have factpos : 0< m.factorization r := by
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
      (show r∈m.factorization.support by simpa [Nat.support_factorization] using hr))
  rw [←pow_two]
  exact local_product_identity (Nat.prime_of_mem_primeFactors hr) factpos

private def productDefect (m : ℕ) : ℚ := 1-((m.totient:ℚ)*((ArithmeticFunction.sigma 1) m:ℚ))/(m:ℚ)^2

private theorem product_term_bounds {m r : ℕ} (rr : r∈m.primeFactors) :
    0≤((r:ℚ)⁻¹)^(m.factorization r+1) ∧ ((r:ℚ)⁻¹)^(m.factorization r+1)≤ 1 := by
  have r1 : (1:ℚ)≤ r := by exact_mod_cast (Nat.prime_of_mem_primeFactors rr).one_le
  exact ⟨by positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ r1)⟩

theorem individual_product_defect {m r : ℕ} (hm : 0< m) (rr : r∈m.primeFactors) :
    ((r:ℚ)⁻¹)^(m.factorization r+1)≤ productDefect m := by
  rw [productDefect,totient_sigma_euler_product hm, mul_div_cancel_left₀ _
    (show (m:ℚ)^2≠0 by positivity)]
  have H := product_term_bounds rr
  have G : ∏ s ∈ m.primeFactors, (1-((s:ℚ)⁻¹)^(m.factorization s+1))≤
      1-((r:ℚ)⁻¹)^(m.factorization r+1) := by
    rw [←Finset.insert_erase rr,Finset.prod_insert (by simp : r∉m.primeFactors.erase r)]
    apply mul_le_of_le_one_right (sub_nonneg.mpr H.2)
    apply Finset.prod_le_one
    · intro s ss
      exact sub_nonneg.mpr (product_term_bounds (Finset.mem_of_mem_erase ss)).2
    · intro s ss
      exact sub_le_self _ (product_term_bounds (Finset.mem_of_mem_erase ss)).1
  linarith only [G]


private theorem product_union_lower {s : Finset ℕ} {f : ℕ→ℚ}
    (h : ∀ r∈s, 0≤ f r ∧ f r≤ 1) :
    0≤(∏ r∈s, (1-f r)) ∧ (1+(∑ r∈s,f r))*(∏ r∈s,(1-f r))≤ 1 := by
  induction s using Finset.induction_on with
  | empty => norm_num
  | @insert a s aa ih =>
    obtain ⟨hb,ub⟩ := ih (fun r hr => h r (Finset.mem_insert_of_mem hr))
    obtain ⟨a0,a1⟩ := h a (Finset.mem_insert_self _ _)
    have S0 : 0≤∑ r∈s,f r := Finset.sum_nonneg fun r hr => (h r (Finset.mem_insert_of_mem hr)).1
    rw [Finset.prod_insert aa,Finset.sum_insert aa]
    refine ⟨mul_nonneg (sub_nonneg.mpr a1) hb,?_⟩
    have H := mul_nonneg a0 (show 0≤(∑ r∈s,f r)+f a by linarith)
    have E : ((1+(f a+(∑ r∈s,f r)))*(1-f a))≤ 1+(∑ r∈s,f r) := by nlinarith only [H]
    have K := (mul_le_mul_of_nonneg_right E hb).trans ub
    nlinarith only [K]

theorem sum_product_defect_bound {m : ℕ} (hm : 0< m) :
    (1-productDefect m)*(∑ r∈m.primeFactors, ((r:ℚ)⁻¹)^(m.factorization r+1))≤ productDefect m := by
  rw [productDefect,totient_sigma_euler_product hm, mul_div_cancel_left₀ _
    (show (m:ℚ)^2≠0 by positivity)]
  have H := (product_union_lower
    (s:=m.primeFactors) (f:=fun r => ((r:ℚ)⁻¹)^(m.factorization r+1))
    (fun _ => product_term_bounds)).2
  nlinarith only [H]

end A056777
end

section
namespace A056777

theorem product_window_square_endpoint {P Q M δ τ σ : ℚ}
    (P5 : 5≤ P) (Q4 : P^4< Q) (mass : M=P^2*Q+δ)
    (mode : (δ=12 ∧ τ=12 ∧ σ=12) ∨ (δ=-12 ∧ τ=-12 ∧ σ=-12) ∨
      (δ=6 ∧ τ=12 ∧ σ=4) ∨ (δ=-6 ∧ τ=-12 ∧ σ=-4)) :
    let T := P*(P-1)*(Q-1)
    let S := (P^2+P+1)*(Q+1)
    P^3*(M^2-(T+τ)*(S+σ))<(9/8:ℚ)*M^2 := by
  let N := P^2*Q
  let T := P*(P-1)*(Q-1)
  let S := (P^2+P+1)*(Q+1)
  let D := P*(P+Q-1)
  let K := Q+2*P+1
  let E := M^2-(T+τ)*(S+σ)
  let E0 := P*Q^2+P^4-P
  change P^3*E<(9/8:ℚ)*M^2
  have P0 : 0< P := by linarith
  have P2 : 25≤ P^2 := by nlinarith only [P5,sq_nonneg (P-5)]
  have P3 : 125≤ P^3 := by
    have H := mul_le_mul P2 P5 (by norm_num : (0:ℚ)≤ 5) (sq_nonneg P)
    nlinarith only [H]
  have P4 : P≤ P^4 := by
    have H := mul_le_mul_of_nonneg_right P3 P0.le
    nlinarith only [H,P5]
  have Qp : P< Q := P4.trans_lt Q4
  have Q0 : 0< Q := lt_trans P0 Qp
  have N0 : 0< N := by dsimp [N]; positivity
  have Nbig : 15625≤ N := by
    have PE := pow_le_pow_left₀ (show (0:ℚ)≤ 5 by decide) P5 6
    have J := mul_le_mul_of_nonneg_left Q4.le (sq_nonneg P)
    norm_num at PE
    dsimp [N]
    nlinarith only [J,PE]
  have N3 : 125*P^3≤ N := by
    have L := mul_le_mul_of_nonneg_left Q4.le (sq_nonneg P)
    have J := mul_le_mul_of_nonneg_left P3 (show 0≤ P^3 by positivity)
    dsimp [N]
    nlinarith only [L,J]
  have N2 : P^12≤ N^2 := by
    have L := mul_le_mul_of_nonneg_left Q4.le (sq_nonneg P)
    have E : P^6≤ N := by dsimp [N]; nlinarith only [L]
    have J := pow_le_pow_left₀ (show 0≤ P^6 by positivity) E 2
    nlinarith only [J]
  have P7 : 1000*P^7≤ N^2 := by
    have PE := pow_le_pow_left₀ (show (0:ℚ)≤ 5 by decide) P5 5
    norm_num at PE
    have J := mul_le_mul_of_nonneg_right PE (show 0≤ P^7 by positivity)
    nlinarith only [J,N2,show 0≤ P^7 by positivity]
  have D0 : 0≤ D := by dsimp [D]; exact mul_nonneg P0.le (by linarith)
  have K0 : 0≤ K := by dsimp [K]; positivity
  have DK : 5*D≤ 2*N := by
    have J := mul_le_mul_of_nonneg_left (show P+Q-1≤ 2*Q by linarith) P0.le
    have L := mul_le_mul_of_nonneg_right P5 (show 0≤ P*Q by positivity)
    dsimp [N,D]
    nlinarith only [J,L]
  have KK : 5*K≤ N := by
    have J : K≤ 4*Q := by dsimp [K]; linarith only [Qp,P5]
    have L := mul_le_mul_of_nonneg_right P2 Q0.le
    dsimp [N]
    nlinarith only [J,L,Q0]
  have CE : E≤ E0+10*N := by
    have e0 : N^2-T*S=E0 := by dsimp [N,T,S,E0]; ring
    have et : T=N-D := by dsimp [T,N,D]; ring
    have es : S=N+D+K := by dsimp [S,N,D,K]; ring
    change M=P^2*Q+δ at mass
    have mg : M=N+δ := mass
    dsimp [E]
    rw [mg]
    rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    all_goals nlinarith only [e0,et,es,DK,KK,D0,K0,N0]
  have D12 : -12≤δ := by
    rcases mode with ⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> norm_num
  have Mlow : (99/100:ℚ)*N≤ M := by
    have M1 : M=N+δ := mass
    linarith only [Nbig,D12,M1]
  have M2 := pow_le_pow_left₀ (show 0≤(99/100:ℚ)*N by positivity) Mlow 2
  have C := mul_le_mul_of_nonneg_left CE (show 0≤ P^3 by positivity)
  have B := mul_le_mul_of_nonneg_right N3 N0.le
  have eqN : P^4*Q^2=N^2 := by dsimp [N]; ring
  dsimp [E0] at C
  nlinarith only [show P^3*E≤ N^2+P^7+10*P^3*N by nlinarith only [C,eqN,show 0≤ P^4 by positivity],
    P7,B,M2,show 0< N^2 by positivity]

end A056777
end

section
namespace A056777
open ArithmeticFunction

theorem square_endpoint_both_modes_singleton_band {p q m : ℕ} {δ τ σ : ℚ}
    (hp : p.Prime) (hq : q.Prime) (p5 : 5≤ p) (q5 : 5≤ q) (hm : 0< m) (odd : Odd m)
    (pq : (p^2).Coprime q) (cop : (p^2*q).Coprime m)
    (card : 3≤ m.primeFactors.card) (many : 6≤ m.primeFactorsList.length)
    (G : (m:ℚ)=(p:ℚ)^2*q+δ)
    (T : (m.totient:ℚ)=((p^2*q).totient:ℚ)+τ)
    (Y : ((ArithmeticFunction.sigma 1) m:ℚ)=((ArithmeticFunction.sigma 1) (p^2*q):ℚ)+σ)
    (mode : (δ=12 ∧ τ=12 ∧ σ=12) ∨ (δ=-12 ∧ τ=-12 ∧ σ=-12) ∨
      (δ=6 ∧ τ=12 ∧ σ=4) ∨ (δ=-6 ∧ τ=-12 ∧ σ=-4)) :
    p^4< q ∧ ((p:ℚ)⁻¹)^4< singletonMoment m ∧
      (p:ℚ)^3*singletonMoment m< 8/7 ∧
      ∀ r∈m.primeFactors, m.factorization r=1 → 8*p^3< 9*r^2 := by
  obtain ⟨q4,_,tlo⟩ := square_endpoint_both_modes_mixed_sector hp hq p5 q5 hm odd pq cop card many G T Y mode
  let P := (p:ℚ)
  let Q := (q:ℚ)
  let M := (m:ℚ)
  let D := productDefect m
  have P5 : 5≤ P := by dsimp [P]; exact_mod_cast p5
  have P0 : 0< P := by linarith
  have M0 : 0< M := by dsimp [M]; exact_mod_cast hm
  have Q4 : P^4< Q := by dsimp [P,Q]; exact_mod_cast q4
  have P3 : 125≤ P^3 := by
    have H := pow_le_pow_left₀ (show (0:ℚ)≤ 5 by decide) P5 3
    norm_num at H
    exact H
  have TN : ((p^2*q).totient:ℚ)=P*(P-1)*(Q-1) := by
    unfold P Q
    rw [Nat.totient_mul pq,Nat.totient_prime_pow hp (by decide),Nat.totient_prime hq]
    norm_num only [Nat.reduceSub,pow_one]
    push_cast [Nat.cast_sub hp.one_le,Nat.cast_sub hq.one_le] <;> ring
  have sq : (ArithmeticFunction.sigma 1) q=q+1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using (sigma_one_apply_prime_pow (i:=1) hq)
  have SN : ((ArithmeticFunction.sigma 1) (p^2*q):ℚ)=(P^2+P+1)*(Q+1) := by
    unfold P Q
    rw [isMultiplicative_sigma.map_mul_of_coprime pq,sigma_one_apply_prime_pow (i:=2) hp,sq]
    norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add]
    push_cast
    ring
  have Hi := product_window_square_endpoint P5 Q4 (show M=P^2*Q+δ from G) mode
  dsimp only at Hi
  have EQ : D*M^2=M^2-(m.totient:ℚ)*((ArithmeticFunction.sigma 1) m:ℚ) := by
    unfold D productDefect M
    field_simp [M0.ne']
  have U : P^3*D< 9/8 := by
    rw [T,TN,Y,SN] at EQ
    have H : (P^3*D)*M^2<(9/8:ℚ)*M^2 := by
      calc
        _ = P^3*(D*M^2) := by ring
        _ = _ := by rw [EQ]
        _ < _ := Hi
    exact lt_of_mul_lt_mul_right H (sq_nonneg M)
  let f : ℕ→ℚ := fun r => ((r:ℚ)⁻¹)^(m.factorization r+1)
  have SS : singletonMoment m≤∑ r∈m.primeFactors,f r := by
    unfold singletonMoment
    apply Finset.sum_le_sum
    intro r rr
    by_cases H : m.factorization r=1
    · simp [f,H]
    · simp only [if_neg H]
      dsimp [f]
      positivity
  have S0 : 0≤ singletonMoment m := by
    unfold singletonMoment
    apply Finset.sum_nonneg
    intro r rr
    split <;> positivity
  have DU : D< 9/1000 := by
    by_contra! h
    have J := mul_le_mul P3 h (show (0:ℚ)≤ 9/1000 by norm_num) (show 0≤ P^3 by positivity)
    norm_num at J
    nlinarith only [J,U]
  have massMoment : (1-D)*singletonMoment m≤ D := by
    have H := sum_product_defect_bound hm
    have H' := mul_le_mul_of_nonneg_left SS (show 0≤ 1-D by linarith only [DU])
    exact H'.trans H
  have Sbound : P^3*singletonMoment m< 8/7 := by
    have W := mul_le_mul_of_nonneg_left massMoment (show 0≤ P^3 by positivity)
    have J := mul_le_mul_of_nonneg_right (show (991/1000:ℚ)≤ 1-D by linarith only [DU])
      (show 0≤ P^3*singletonMoment m by positivity)
    nlinarith only [W,J,U]
  refine ⟨q4,tlo,Sbound,?_⟩
  intro r rr hr
  have r0 : (0:ℚ)< r := by exact_mod_cast Nat.pos_of_mem_primeFactors rr
  have H := individual_product_defect hm rr
  rw [hr] at H
  have H' : ((r:ℚ)⁻¹)^2≤ D := H
  have L := (mul_le_mul_of_nonneg_left H' (show 0≤ P^3 by positivity)).trans_lt U
  have B := mul_lt_mul_of_pos_right L (show 0<(r:ℚ)^2 by positivity)
  have E : P^3*((r:ℚ)⁻¹)^2*(r:ℚ)^2=P^3 := by field_simp [r0.ne']
  rw [E] at B
  have B' : 8*(p:ℚ)^3< 9*(r:ℚ)^2 := by dsimp [P] at B; linarith only [B]
  exact_mod_cast B'


private theorem reciprocal_union_bound {s : Finset ℕ}
    (Hs : ∀ a∈s, 0≤(a:ℚ)⁻¹ ∧ (a:ℚ)⁻¹≤ 1) :
    0≤(∏ a∈s,(1-(a:ℚ)⁻¹)) ∧
      1-(∏ a∈s,(1-(a:ℚ)⁻¹))≤∑ a∈s,(a:ℚ)⁻¹ := by
  induction s using Finset.induction_on with
  | empty => norm_num
  | @insert a s aa ih =>
    obtain ⟨prod0,u⟩ := ih (fun r hr => Hs r (Finset.mem_insert_of_mem hr))
    obtain ⟨a0,a1⟩ := Hs a (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert aa,Finset.sum_insert aa]
    refine ⟨mul_nonneg (sub_nonneg.mpr a1) prod0,?_⟩
    let A := ∏ r∈s,(1-(r:ℚ)⁻¹)
    let S := ∑ r∈s,(r:ℚ)⁻¹
    change 1-A≤ S at u
    change 1-(1-(a:ℚ)⁻¹)*A≤(a:ℚ)⁻¹+S
    have H := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr a1)
    have S0 : 0≤ S := Finset.sum_nonneg fun r hr => (Hs r (Finset.mem_insert_of_mem hr)).1
    have J := mul_nonneg S0 a0
    nlinarith only [H,J]

theorem squarefree_singleton_band_many {p m : ℕ} (p0 : 0< p) (hm : 0< m)
    (F : ∀ r∈m.primeFactors, m.factorization r=1)
    (lower : (p:ℚ)⁻¹≤ normDeficit m)
    (upper : (p:ℚ)^3*singletonMoment m< 8/7) :
    7*p< 8*m.primeFactors.card := by
  let P := (p:ℚ)
  let c := (m.primeFactors.card:ℚ)
  let S := ∑ r∈m.primeFactors,(r:ℚ)⁻¹
  let T := singletonMoment m
  have P0 : 0< P := by dsimp [P]; exact_mod_cast p0
  have M0 : 0<(m:ℚ) := by exact_mod_cast hm
  have Pprod : (m.totient:ℚ)/m=∏ r∈m.primeFactors,(1-(r:ℚ)⁻¹) := by
    apply (div_eq_iff M0.ne').2
    simpa [mul_comm] using (Nat.totient_eq_mul_prod_factors m :
      (m.totient:ℚ)=(m:ℚ)*(∏ r∈m.primeFactors, (1-(r:ℚ)⁻¹)))
  have Sbound : normDeficit m≤ S := by
    unfold normDeficit S
    rw [Pprod]
    apply (reciprocal_union_bound fun r hr => ⟨by positivity,inv_le_one_of_one_le₀
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).one_le)⟩).2
  have TC : (∑ r∈m.primeFactors, ((r:ℚ)⁻¹)^2)=T := by
    unfold T singletonMoment
    apply Finset.sum_congr rfl
    intro r hr
    simp [F r hr]
  have C : S^2≤ c*T := by
    have H := Finset.sum_mul_sq_le_sq_mul_sq m.primeFactors (fun _ => (1:ℚ)) (fun r => (r:ℚ)⁻¹)
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at H
    rw [TC] at H
    exact H
  have J := pow_le_pow_left₀ (show 0≤ P⁻¹ by positivity) (lower.trans Sbound) 2
  have A := mul_le_mul_of_nonneg_left (J.trans C) (show 0≤ P^3 by positivity)
  have E : P^3*(P⁻¹)^2=P := by field_simp [P0.ne']
  rw [E] at A
  change P^3*T< 8/7 at upper
  by_contra! h
  have H : 8*c≤ 7*P := by dsimp [c,P]; exact_mod_cast h
  have cpos : 0< c := by
    by_contra! U
    have EQ : c=0 := le_antisymm U (by positivity)
    rw [EQ] at A
    linarith only [A,P0]
  have U := mul_lt_mul_of_pos_right upper cpos
  nlinarith only [A,H,U]

end A056777
end

section
namespace A056777

private def repetitionCore (m : ℕ) : ℕ := ∏ r∈m.primeFactors, r^(m.factorization r-1)
private def excessExp (m : ℕ) : ℕ := ∑ r∈m.primeFactors, (m.factorization r-1)

private theorem factor_pos {m r : ℕ} (hr : r∈m.primeFactors) :
    0< m.factorization r := by
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
      (show r∈m.factorization.support by simpa [Nat.support_factorization] using hr))

theorem repetition_core_dvd {m : ℕ} (hm : 0< m) :
    repetitionCore m∣m ∧ repetitionCore m∣m.totient := by
  constructor
  · have H := Nat.prod_factorization_pow_eq_self hm.ne'
    change (∏ r∈m.primeFactors,r^(m.factorization r))=m at H
    nth_rw 2 [←H]
    unfold repetitionCore
    apply Finset.prod_dvd_prod_of_dvd
    intro r rr
    exact pow_dvd_pow _ (by omega)
  · rw [Nat.totient_eq_prod_factorization hm.ne']
    change repetitionCore m∣(∏ r∈m.primeFactors,r^(m.factorization r-1)*(r-1))
    rw [Finset.prod_mul_distrib]
    apply dvd_mul_right

theorem repetition_core_pos {m : ℕ} : 0< repetitionCore m := by
  unfold repetitionCore
  exact Finset.prod_pos fun _ hr => pow_pos (Nat.pos_of_mem_primeFactors hr) _

theorem repetition_core_lower {m b : ℕ}
    (h : ∀ r∈m.primeFactors, b≤ r) :
    b^(excessExp m)≤ repetitionCore m := by
  unfold excessExp repetitionCore
  rw [←Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod'
  intro r rr
  exact Nat.pow_le_pow_left (h r rr) _

theorem excess_exp_add_card {m : ℕ} :
    excessExp m+m.primeFactors.card=m.primeFactorsList.length := by
  have E : m.primeFactorsList.toFinset=m.primeFactors := by
    ext x
    exact List.mem_toFinset.trans Nat.mem_primeFactors_iff_mem_primeFactorsList.symm
  have H := List.sum_toFinset_count_eq_length m.primeFactorsList
  rw [E] at H
  simp_rw [Nat.primeFactorsList_count_eq] at H
  rw [←H]
  unfold excessExp
  have J : m.primeFactors.card=∑ _∈m.primeFactors, (1:ℕ) := by simp
  rw [J,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r rr
  have K := factor_pos rr
  omega

theorem repetition_core_cubic_divisibility {p q m : ℕ} {δ τ : ℤ}
    (hm : 0< m) (G : (m:ℤ)=(p:ℤ)^2*q+δ)
    (T : (m.totient:ℤ)=(p:ℤ)*((p:ℤ)-1)*((q:ℤ)-1)+τ) :
    (repetitionCore m:ℤ)∣(p:ℤ)^2*((p:ℤ)-1)+(p:ℤ)*(δ-τ)-δ := by
  obtain ⟨A,B⟩ := repetition_core_dvd hm
  have AI : (repetitionCore m:ℤ)∣(m:ℤ) := by exact_mod_cast A
  have BI : (repetitionCore m:ℤ)∣(m.totient:ℤ) := by exact_mod_cast B
  have H := dvd_sub (dvd_mul_of_dvd_right (dvd_sub AI BI) (p:ℤ)) AI
  have E : (p:ℤ)*((m:ℤ)-(m.totient:ℤ))-(m:ℤ)=
      (p:ℤ)^2*((p:ℤ)-1)+(p:ℤ)*(δ-τ)-δ := by rw [G,T]; ring
  exact E ▸ H

theorem square_endpoint_repetition_budget {p q m : ℕ} {δ τ : ℤ}
    (p5 : 5≤ p) (hm : 0< m) (large : ∀ r∈m.primeFactors,p+2≤ r)
    (G : (m:ℤ)=(p:ℤ)^2*q+δ)
    (T : (m.totient:ℤ)=(p:ℤ)*((p:ℤ)-1)*((q:ℤ)-1)+τ)
    (bounds : -12≤δ ∧ δ≤ 12 ∧ -6≤δ-τ ∧ δ-τ≤ 6) :
    excessExp m≤ 2 ∧ m.primeFactorsList.length≤ m.primeFactors.card+2 := by
  let P := (p:ℤ)
  let C := (p:ℤ)^2*((p:ℤ)-1)+(p:ℤ)*(δ-τ)-δ
  have P5 : 5≤ P := by dsimp [P]; exact_mod_cast p5
  have P2 : 25≤ P^2 := by nlinarith only [P5,sq_nonneg (P-5)]
  have C0 : 0< C := by
    have H := mul_le_mul_of_nonneg_left bounds.2.2.1 (show 0≤ P by linarith)
    have J := mul_le_mul (show (19:ℤ)≤ P^2-6 by linarith only [P2])
      (show (4:ℤ)≤ P-1 by linarith) (by decide : (0:ℤ)≤ 4) (by linarith only [P2])
    change 0< P^2*(P-1)+P*(δ-τ)-δ
    nlinarith only [H,J,P5,bounds.2.1]
  have C1 : C<(P+2)^3 := by
    have H := mul_le_mul_of_nonneg_left bounds.2.2.2 (show 0≤ P by linarith)
    change P^2*(P-1)+P*(δ-τ)-δ<(P+2)^3
    nlinarith only [H,P5,P2,bounds.1]
  have d : (repetitionCore m:ℤ)∣C := repetition_core_cubic_divisibility hm G T
  have R := Int.le_of_dvd C0 d
  have q : excessExp m≤ 2 := by
    by_contra! h
    have L := (Nat.pow_le_pow_right (show 0< p+2 by omega) (show 3≤ excessExp m by omega)).trans
      (repetition_core_lower large)
    have I : (P+2)^3≤(repetitionCore m:ℤ) := by dsimp [P]; exact_mod_cast L
    linarith only [I,R,C1]
  exact ⟨q,by have H := excess_exp_add_card (m:=m); omega⟩


theorem prime_pow_dvd_repetition_core {m r : ℕ} (hr : r∈m.primeFactors) :
    r^(m.factorization r-1)∣repetitionCore m := Finset.dvd_prod_of_mem _ hr

theorem reverse_square_endpoint_no_cube {p m r : ℕ} (p5 : 5≤ p)
    (rp : r.Prime) (rlo : p+2≤ r) (rr : r∈m.primeFactors)
    (D : repetitionCore m∣p^2*(p-1)+12) :
    m.factorization r≤ 2 := by
  by_contra! h
  have K : r^2∣p^2*(p-1)+12 := ((pow_dvd_pow r (show 2≤ m.factorization r-1 by omega)).trans
    (prime_pow_dvd_repetition_core rr)).trans D
  let Q := p^2-3*p+6
  have p3 : 3*p≤ p^2 := by nlinarith only [p5,sq_nonneg (p-3)]
  have poly : p^2*(p-1)+12=(p+2)*Q := by
    have H := Nat.sub_add_cancel p3
    have H' := Nat.sub_add_cancel (show 1≤ p by omega)
    dsimp [Q]
    nlinarith only [H,H',congrArg (fun z : ℕ => z*(p+2)) H,
      congrArg (fun z : ℕ => z*p^2) H']
  rw [poly] at K
  have F : r∣(p+2)*Q := (dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans K
  rcases rp.dvd_mul.mp F with A|B
  · have eq : r=p+2 := le_antisymm (Nat.le_of_dvd (by omega) A) rlo
    rw [←eq,pow_two] at K
    have Qr : r∣Q := Nat.dvd_of_mul_dvd_mul_left rp.pos K
    have D16 : r∣16 := by
      have E : Q+7*(p+2)=(p+2)^2+16 := by
        dsimp [Q]
        nlinarith only [Nat.sub_add_cancel p3]
      have S : r∣Q+7*(p+2) := dvd_add Qr (dvd_mul_of_dvd_right (by rw [←eq]) 7)
      have V : r∣(p+2)^2 := by rw [←eq]; exact dvd_pow_self _ (by decide)
      have U := Nat.dvd_sub S V
      rwa [E, Nat.add_sub_cancel_left] at U
    have D2 : r∣2^4 := by simpa using D16
    have E2 := rp.dvd_of_dvd_pow D2
    have : r≤ 2 := Nat.le_of_dvd (by decide) E2
    omega
  · by_cases eq : r=p+2
    · have R : r∣p+2 := by rw [eq]
      have E : Q+7*(p+2)=(p+2)^2+16 := by
        dsimp [Q]
        nlinarith only [Nat.sub_add_cancel p3]
      have S : r∣Q+7*(p+2) := dvd_add B (dvd_mul_of_dvd_right R 7)
      have V : r∣(p+2)^2 := dvd_pow R (by decide)
      have D16 := Nat.dvd_sub S V
      rw [E, Nat.add_sub_cancel_left] at D16
      have D2 : r∣2^4 := by simpa using D16
      have E2 := rp.dvd_of_dvd_pow D2
      have : r≤ 2 := Nat.le_of_dvd (by decide) E2
      omega
    · have NR : ¬r∣p+2 := by
        intro A
        exact eq (le_antisymm (Nat.le_of_dvd (by omega) A) rlo)
      have C : (r^2).Coprime (p+2) := (rp.coprime_iff_not_dvd.mpr NR).pow_left 2
      have V : r^2∣Q := C.dvd_of_dvd_mul_left K
      have Q0 : 0< Q := by dsimp [Q]; omega
      have L := Nat.le_of_dvd Q0 V
      have U := Nat.pow_le_pow_left rlo 2
      dsimp [Q] at L
      have B := Nat.sub_add_cancel p3
      nlinarith only [L,U,B,p5]


theorem excess_exp_small_singletons {m : ℕ} (H : excessExp m≤ 2)
    (many : 6≤ m.primeFactorsList.length) :
    2≤(m.primeFactors.filter (fun r => m.factorization r=1)).card ∧
    ∀ r∈m.primeFactors, m.factorization r≤ 3 := by
  let f := m.primeFactors
  let t := f.filter (fun r => m.factorization r=1)
  let u := f.filter (fun r => m.factorization r≠1)
  have fsize : 4≤ f.card := by
    have H' := excess_exp_add_card (m:=m)
    dsimp [f]
    omega
  have usz : u.card≤ 2 := by
    have A : u.card≤∑ r∈u,(m.factorization r-1) := by
      conv_lhs => rw [show u.card=∑ _∈u, (1:ℕ) by simp]
      apply Finset.sum_le_sum
      intro r hr
      have rs := Finset.mem_filter.mp hr
      have e := factor_pos rs.1
      omega
    have B : (∑ r∈u,(m.factorization r-1))≤ excessExp m := by
      unfold excessExp
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega
  have balanced : t.card+u.card=f.card := by
    simpa [t,u] using (Finset.card_filter_add_card_filter_not
      (s:=f) (fun r => m.factorization r=1))
  refine ⟨by change 2≤ t.card; omega,?_⟩
  intro r rr
  have J : m.factorization r-1≤ excessExp m := by
    unfold excessExp
    exact Finset.single_le_sum (f:=fun r => m.factorization r-1) (fun _ _ => Nat.zero_le _) rr
  omega

theorem reverse_square_endpoint_two_repeated {p m r s : ℕ} (p5 : 5≤ p)
    (rp : r.Prime) (sp : s.Prime) (rs : r≠s) (rlo : p+2≤ r) (slo : p+2≤ s)
    (rr : r∈m.primeFactors) (ss : s∈m.primeFactors)
    (re : 2≤ m.factorization r) (se : 2≤ m.factorization s)
    (D : repetitionCore m∣p^2*(p-1)+12) :
    r=p+2 ∨ s=p+2 := by
  have R : r∣p^2*(p-1)+12 :=
    ((dvd_pow_self _ (show m.factorization r-1≠0 by omega)).trans
      (prime_pow_dvd_repetition_core rr)).trans D
  have S : s∣p^2*(p-1)+12 :=
    ((dvd_pow_self _ (show m.factorization s-1≠0 by omega)).trans
      (prime_pow_dvd_repetition_core ss)).trans D
  let Q := p^2-3*p+6
  have p3 : 3*p≤ p^2 := by nlinarith only [p5,sq_nonneg (p-3)]
  have poly : p^2*(p-1)+12=(p+2)*Q := by
    have H := Nat.sub_add_cancel p3
    have H' := Nat.sub_add_cancel (show 1≤ p by omega)
    dsimp [Q]
    nlinarith only [H,H',congrArg (fun z : ℕ => z*(p+2)) H,
      congrArg (fun z : ℕ => z*p^2) H']
  rw [poly] at R S
  rcases rp.dvd_mul.mp R with A|B
  · exact Or.inl (le_antisymm (Nat.le_of_dvd (by omega) A) rlo)
  rcases sp.dvd_mul.mp S with A|C
  · exact Or.inr (le_antisymm (Nat.le_of_dvd (by omega) A) slo)
  have cop : r.Coprime s := (Nat.coprime_primes rp sp).mpr rs
  have V := cop.mul_dvd_of_dvd_of_dvd B C
  have W := Nat.le_of_dvd (show 0< Q by dsimp [Q]; omega) V
  have U := Nat.mul_le_mul rlo slo
  dsimp [Q] at W
  nlinarith only [W,U,Nat.sub_add_cancel p3,p5]

end A056777
end

section
namespace A056777

theorem two_prime_deficit_lower {m r s : ℕ} (hm : 0< m)
    (rr : r∈m.primeFactors) (ss : s∈m.primeFactors) (rs : r≠s) :
    (r:ℤ)*s*((m:ℤ)-(m.totient:ℤ))≥(m:ℤ)*((r:ℤ)+s-1) := by
  let f := m.primeFactors
  let u := (f.erase r).erase s
  have se : s∈f.erase r := Finset.mem_erase.mpr ⟨rs.symm,ss⟩
  have N : r∉insert s u := by
    rw [show insert s u=f.erase r by exact Finset.insert_erase se]
    simp
  have E : f=insert r (insert s u) := by
    rw [show insert s u=f.erase r by exact Finset.insert_erase se,Finset.insert_erase rr]
  have F {t : ℕ} (ht : t∈f) : 0≤ 1-(t:ℚ)⁻¹ ∧ 1-(t:ℚ)⁻¹≤ 1 := by
    have H : (1:ℚ)≤ t := by exact_mod_cast (Nat.prime_of_mem_primeFactors ht).one_le
    exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ H), sub_le_self _ (by positivity)⟩
  have U : (∏ t∈u,(1-(t:ℚ)⁻¹))≤ 1 := by
    apply Finset.prod_le_one
    · intro t ht
      exact (F (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht))).1
    · intro t ht
      exact (F (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht))).2
  have Phi := (Nat.totient_eq_mul_prod_factors m :
    (m.totient:ℚ)=(m:ℚ)*(∏ t∈f,(1-(t:ℚ)⁻¹)))
  change (m.totient:ℚ)=(m:ℚ)*(∏ t∈f,(1-(t:ℚ)⁻¹)) at Phi
  rw [E,Finset.prod_insert N,Finset.prod_insert (by simp [u] : s∉u)] at Phi
  have B := mul_le_mul_of_nonneg_left U (show 0≤(m:ℚ)*(1-(r:ℚ)⁻¹)*(1-(s:ℚ)⁻¹) from
    mul_nonneg (mul_nonneg (by positivity) (F rr).1) (F ss).1)
  have T : (m.totient:ℚ)≤(m:ℚ)*(1-(r:ℚ)⁻¹)*(1-(s:ℚ)⁻¹) := by
    rw [Phi]
    linarith only [B]
  have R0 : (0:ℚ)< r := by exact_mod_cast Nat.pos_of_mem_primeFactors rr
  have S0 : (0:ℚ)< s := by exact_mod_cast Nat.pos_of_mem_primeFactors ss
  have Et : ((r:ℚ)*s)*((m:ℚ)*(1-(r:ℚ)⁻¹)*(1-(s:ℚ)⁻¹))=
      (m:ℚ)*((r:ℚ)-1)*((s:ℚ)-1) := by field_simp [R0.ne',S0.ne']
  have J := mul_le_mul_of_nonneg_left T (show 0≤(r:ℚ)*s by positivity)
  rw [Et] at J
  have A : (r:ℚ)*s*((m:ℚ)-(m.totient:ℚ))≥(m:ℚ)*((r:ℚ)+s-1) := by nlinarith only [J]
  exact_mod_cast A

private theorem reverse_core_second_square_bound {p s : ℕ}
    (pp : p.Prime) (p5 : 5≤ p) (sp : s.Prime) (slo : p+2≤ s) (hne : s≠p+2)
    (D : s∣p^2*(p-1)+12) : 2*s≤ p^2-3*p+6 := by
  let Q := p^2-3*p+6
  have p3 : 3*p≤ p^2 := by nlinarith only [p5,sq_nonneg (p-3)]
  have poly : p^2*(p-1)+12=(p+2)*Q := by
    have H := Nat.sub_add_cancel p3
    have H' := Nat.sub_add_cancel (show 1≤ p by omega)
    dsimp [Q]
    nlinarith only [H,H',congrArg (fun z : ℕ => z*(p+2)) H,
      congrArg (fun z : ℕ => z*p^2) H']
  rw [poly] at D
  have ND : ¬s∣p+2 := fun h => hne (le_antisymm (Nat.le_of_dvd (by omega) h) slo)
  have SQ := (sp.dvd_mul.mp D).resolve_left ND
  have E : 2∣Q := by
    have po := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
    have p2o : p^2%2=1 := by rw [pow_two,Nat.mul_mod,po]
    have p3o : (3*p)%2=1 := by rw [Nat.mul_mod,po]
    have R := Nat.sub_add_cancel p3
    dsimp [Q]
    omega
  have C : (2:ℕ).Coprime s := (Nat.coprime_primes Nat.prime_two sp).mpr (by omega)
  exact Nat.le_of_dvd (show 0< Q by unfold Q; omega) (C.mul_dvd_of_dvd_of_dvd E SQ)

theorem reverse_square_endpoint_no_two_repeated {p q m r s : ℕ} (pp : p.Prime) (p5 : 5≤ p)
    (hm : 0< m) (rlo : p+2≤ r) (slo : p+2≤ s) (rr : r∈m.primeFactors) (ss : s∈m.primeFactors)
    (rs : r≠s) (re : 2≤ m.factorization r) (se : 2≤ m.factorization s)
    (G : (m:ℤ)=(p:ℤ)^2*q-12)
    (T : (m.totient:ℤ)=(p:ℤ)*((p:ℤ)-1)*((q:ℤ)-1)-12) :
    False := by
  have rp := Nat.prime_of_mem_primeFactors rr
  have sp := Nat.prime_of_mem_primeFactors ss
  have G' : (m:ℤ)=(p:ℤ)^2*q+(-12) := by linarith only [G]
  have T' : (m.totient:ℤ)=(p:ℤ)*((p:ℤ)-1)*((q:ℤ)-1)+(-12) := by linarith only [T]
  have D := repetition_core_cubic_divisibility hm G' T'
  have DN : repetitionCore m∣p^2*(p-1)+12 := by
    have E : (p:ℤ)^2*((p:ℤ)-1)+(p:ℤ)*((-12:ℤ)-(-12))-(-12)=((p^2*(p-1)+12:ℕ):ℤ) := by
      push_cast [Nat.cast_sub pp.one_le]
      ring
    rw [E] at D
    exact_mod_cast D
  have W := reverse_square_endpoint_two_repeated p5 rp sp rs rlo slo rr ss re se DN
  have aux {a b : ℕ} (he : a=p+2) (hb : b∈m.primeFactors) (ha : a∈m.primeFactors)
      (ab : a≠b) (eb : 2≤ m.factorization b) (ea : 2≤ m.factorization a) (blo : p+2≤ b) : False := by
    have bp := Nat.prime_of_mem_primeFactors hb
    have ap := Nat.prime_of_mem_primeFactors ha
    have BD : b∣p^2*(p-1)+12 := ((dvd_pow_self _ (show m.factorization b-1≠0 by omega)).trans
      (prime_pow_dvd_repetition_core hb)).trans DN
    have B := reverse_core_second_square_bound pp p5 bp blo (by omega) BD
    have da := (Nat.Prime.pow_dvd_iff_le_factorization ap hm.ne').mpr ea
    have db := (Nat.Prime.pow_dvd_iff_le_factorization bp hm.ne').mpr eb
    have cop : (a^2).Coprime (b^2) := ((Nat.coprime_primes ap bp).mpr ab).pow 2 2
    have mass := Nat.le_of_dvd hm (cop.mul_dvd_of_dvd_of_dvd da db)
    have J := two_prime_deficit_lower hm ha hb ab
    let P := (p:ℤ)
    let A := (a:ℤ)
    let B' := (b:ℤ)
    let M := (m:ℤ)
    let C := (p:ℤ)^2*((p:ℤ)-1)+12
    have Aeq : A=P+2 := by dsimp [A,P]; exact_mod_cast he
    have P5 : 5≤ P := by dsimp [P]; exact_mod_cast p5
    have Bmin : P+2≤ B' := by dsimp [P,B']; exact_mod_cast blo
    have P3 : 3*p≤ p^2 := by nlinarith only [p5,sq_nonneg (p-3)]
    have BU : 2*B'≤ P^2-3*P+6 := by
      dsimp [P,B']
      have BI : ((2*b:ℕ):ℤ)≤((p^2-3*p+6:ℕ):ℤ) := by exact_mod_cast B
      push_cast [Nat.cast_sub P3] at BI
      exact BI
    have massI : (A*B')^2≤ M := by
      have W : A^2*B'^2≤ M := by dsimp [A,B',M]; exact_mod_cast mass
      nlinarith only [W]
    have M0 : 0< M := by dsimp [M]; exact_mod_cast hm
    have CE : P*((m:ℤ)-(m.totient:ℤ))=M+C := by dsimp [P,M,C]; rw [G,T]; ring
    have J0 := mul_le_mul_of_nonneg_left J (show 0≤ P by linarith)
    change P*(M*(A+B'-1))≤ P*(A*B'*((m:ℤ)-(m.totient:ℤ))) at J0
    have J1 : M*(P*(A-1)-2*B')≤(A*B')*C := by
      have X : P*(A*B'*((m:ℤ)-(m.totient:ℤ)))=(A*B')*(M+C) := by
        convert congrArg (fun z : ℤ => (A*B')*z) CE using 1 <;> ring
      rw [X] at J0
      rw [Aeq] at J0 ⊢
      nlinarith only [J0]
    have J2 : (4*P-6)*M≤(A*B')*C := by
      have H : 4*P-6≤ P*(A-1)-2*B' := by rw [Aeq]; nlinarith only [BU]
      have W := mul_le_mul_of_nonneg_right H M0.le
      simpa only [mul_comm M (P*(A-1)-2*B'),mul_comm M (4*P-6)] using W.trans (by simpa only [mul_comm M (P*(A-1)-2*B')] using J1)
    have J3 := mul_le_mul_of_nonneg_left massI (show 0≤ 4*P-6 by linarith)
    have J4 : (A*B')*((4*P-6)*(A*B'))≤(A*B')*C := by
      calc
        _ = (4*P-6)*(A*B')^2 := by ring
        _ ≤ _ := J3.trans J2
    have A0 : 0< A := by linarith
    have B0 : 0< B' := by linarith
    have J5 := le_of_mul_le_mul_left J4 (mul_pos A0 B0)
    have J6 := mul_le_mul_of_nonneg_left Bmin (show 0≤ A by linarith)
    have J7 := mul_le_mul_of_nonneg_left J6 (show 0≤ 4*P-6 by linarith)
    rw [Aeq] at J7 J5
    have X : (4*P-6)*(P+2)*(P+2)> C := by
      have H := mul_nonneg (show 0≤ P-5 by linarith) (show 0≤ 3*P^2+26*P+122 by positivity)
      dsimp [C,P] at *
      nlinarith only [H,P5]
    have W : (4*P-6)*(P+2)*(P+2)≤ C := by nlinarith only [J7,J5]
    exact (not_lt_of_ge W) X
  rcases W with z|z
  · exact aux z ss rr rs se re slo
  · exact aux z rr ss rs.symm re se rlo

end A056777
end

section
namespace A056777
open ArithmeticFunction

theorem square_endpoint_both_modes_repetition_reduction {p q m : ℕ} {δ τ σ : ℤ}
    (hp : p.Prime) (hq : q.Prime) (p5 : 5≤ p) (q5 : 5≤ q) (hm : 0< m) (odd : Odd m)
    (pq : (p^2).Coprime q) (cop : (p^2*q).Coprime m)
    (card : 3≤ m.primeFactors.card) (many : 6≤ m.primeFactorsList.length)
    (G : (m:ℤ)=(p:ℤ)^2*q+δ)
    (T : (m.totient:ℤ)=((p^2*q).totient:ℤ)+τ)
    (Y : ((ArithmeticFunction.sigma 1) m:ℤ)=((ArithmeticFunction.sigma 1) (p^2*q):ℤ)+σ)
    (mode : (δ=12 ∧ τ=12 ∧ σ=12) ∨ (δ=-12 ∧ τ=-12 ∧ σ=-12) ∨
      (δ=6 ∧ τ=12 ∧ σ=4) ∨ (δ=-6 ∧ τ=-12 ∧ σ=-4)) :
    p^4< q ∧ excessExp m≤ 2 ∧ 4≤ m.primeFactors.card ∧
      2≤(m.primeFactors.filter (fun r => m.factorization r=1)).card ∧
      (∀ r∈m.primeFactors, m.factorization r≤ 3) ∧
      (δ=-12 → (∀ r∈m.primeFactors, m.factorization r≤ 2) ∧
        ∀ r∈m.primeFactors, ∀ s∈m.primeFactors, 2≤ m.factorization r → 2≤ m.factorization s → r=s) := by
  have GQ : (m:ℚ)=(p:ℚ)^2*q+(δ:ℚ) := by exact_mod_cast G
  have TQ : (m.totient:ℚ)=((p^2*q).totient:ℚ)+(τ:ℚ) := by exact_mod_cast T
  have YQ : ((ArithmeticFunction.sigma 1) m:ℚ)=((ArithmeticFunction.sigma 1) (p^2*q):ℚ)+(σ:ℚ) := by exact_mod_cast Y
  have modeQ : ((δ:ℚ)=12 ∧ (τ:ℚ)=12 ∧ (σ:ℚ)=12) ∨
      ((δ:ℚ)=-12 ∧ (τ:ℚ)=-12 ∧ (σ:ℚ)=-12) ∨
      ((δ:ℚ)=6 ∧ (τ:ℚ)=12 ∧ (σ:ℚ)=4) ∨ ((δ:ℚ)=-6 ∧ (τ:ℚ)=-12 ∧ (σ:ℚ)=-4) := by
    rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> norm_num
  have ⟨q4,large,_⟩ := square_endpoint_both_modes_mixed_sector hp hq p5 q5 hm odd pq cop card many GQ TQ YQ modeQ
  have TN : ((p^2*q).totient:ℤ)=(p:ℤ)*((p:ℤ)-1)*((q:ℤ)-1) := by
    rw [Nat.totient_mul pq,Nat.totient_prime_pow hp (by decide),Nat.totient_prime hq]
    norm_num only [Nat.reduceSub,pow_one]
    push_cast [Nat.cast_sub hp.one_le,Nat.cast_sub hq.one_le] <;> ring
  rw [TN] at T
  have bounds : -12≤δ ∧ δ≤ 12 ∧ -6≤δ-τ ∧ δ-τ≤ 6 := by
    rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> norm_num
  obtain ⟨E,L⟩ := square_endpoint_repetition_budget p5 hm large G T bounds
  obtain ⟨two,cubes⟩ := excess_exp_small_singletons E many
  refine ⟨q4,E,by omega,two,cubes,?_⟩
  intro hd
  have ht : τ=-12 := by
    rcases mode with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega
  have D := repetition_core_cubic_divisibility hm G T
  rw [hd,ht] at D
  have EQ : (p:ℤ)^2*((p:ℤ)-1)+(p:ℤ)*((-12:ℤ)-(-12))-(-12)=((p^2*(p-1)+12:ℕ):ℤ) := by
    push_cast [Nat.cast_sub hp.one_le]
    ring
  rw [EQ] at D
  have DN : repetitionCore m∣p^2*(p-1)+12 := by exact_mod_cast D
  refine ⟨?_,?_⟩
  · intro r hr
    exact reverse_square_endpoint_no_cube p5 (Nat.prime_of_mem_primeFactors hr) (large r hr) hr DN
  · intro r rr s ss re se
    by_contra hn
    exact reverse_square_endpoint_no_two_repeated (q:=q) hp p5 hm (large r rr) (large s ss) rr ss hn re se
      (by simpa [hd,sub_eq_add_neg] using G) (by simpa [ht,sub_eq_add_neg] using T)

end A056777
end

section
namespace A056777.SquarefreePrefix

private theorem next_pow_four {w : ℕ} (W : 21≤ w) : (w+1)^4< 2*w^4 := by
  let z := (w:ℤ)-21
  have Z : 0≤ z := by dsimp [z]; omega
  have E : 2*(w:ℤ)^4-((w:ℤ)+1)^4=
      z^4+80*z^3+2388*z^2+31496*z+154706 := by dsimp [z]; ring
  have P : 0< z^4+80*z^3+2388*z^2+31496*z+154706 := by positivity
  have F : ((w:ℤ)+1)^4< 2*(w:ℤ)^4 := by linarith only [E,P]
  exact_mod_cast F

private theorem exp_cut {w : ℕ} (W : 21≤ w) : 3*8^4*w^4< 7^4*2^w := by
  obtain ⟨k,E⟩ : ∃ k, w=21+k := ⟨w-21,by omega⟩
  subst w
  clear W
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.add_succ,pow_succ (2:ℕ)]
    calc
      _ < 3*8^4*(2*(21+k)^4) :=
        Nat.mul_lt_mul_of_pos_left (next_pow_four (by omega)) (by decide)
      _ = 3*8^4*(21+k)^4*2 := by ring
      _ < (7^4*2^(21+k))*2 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ = _ := by ring

private def constTerm (p : ℕ) (τ σ : ℤ) : ℤ :=
  -2*(p:ℤ)*((p:ℤ)-1)*((p:ℤ)^2+p+1)+((p:ℤ)^2+p+1)*τ-(p:ℤ)*((p:ℤ)-1)*σ

theorem squarefree_modular_cut {p w : ℕ} {τ σ : ℤ}
    (hp : p.Prime) (p5 : 5≤ p) (many : 6≤ w) (mom : 7*p< 8*w)
    (mode : (τ=12 ∧ σ=12) ∨ (τ=-12 ∧ σ=-12) ∨ (τ=12 ∧ σ=4) ∨ (τ=-12 ∧ σ=-4))
    (dvd : (2:ℤ)^w∣constTerm p τ σ) :
    p=7 ∧ τ=12 ∧ σ=12 ∧ 7≤ w ∧ w≤ 9 := by
  have p23 : p< 23 := by
    by_contra! p23
    have wh : 21≤ w := by omega
    have E := exp_cut wh
    have L := Nat.pow_le_pow_left (le_of_lt mom) 4
    have B : 3*p^4< 2^w := by
      have U : 7^4*(3*p^4)≤ 3*8^4*w^4 := by
        calc
          _ = 3*(7*p)^4 := by ring
          _ ≤ 3*(8*w)^4 := Nat.mul_le_mul_left 3 L
          _ = _ := by ring
      exact Nat.lt_of_mul_lt_mul_left (U.trans_lt E)
    let P := (p:ℤ)
    have P5 : 5≤ P := by dsimp [P]; exact_mod_cast p5
    have a1 : 0≤ P-5 := by omega
    have a2 : 25≤ P^2 := by nlinarith only [P5,sq_nonneg (P-5)]
    have t1 := mul_nonneg a1 (sq_nonneg P)
    have t2 := mul_nonneg a1 (show 0≤ P^3 by positivity)
    have t3 := mul_nonneg a1 (show 0≤ P^2-25 by omega)
    have bounds : 0< -constTerm p τ σ ∧ -constTerm p τ σ< 3*P^4 := by
      rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      dsimp [constTerm,P] at * <;> constructor <;> nlinarith only [P5,a2,t1,t2,t3]
    have D := Int.le_of_dvd bounds.1 (dvd_neg.mpr dvd)
    have C : 3*P^4<(2:ℤ)^w := by dsimp [P]; exact_mod_cast B
    linarith only [D,bounds.2,C]
  have B : (2:ℤ)^(max 6 (7*p/8+1))∣constTerm p τ σ := by
    exact (pow_dvd_pow _ (show max 6 (7*p/8+1)≤ w by omega)).trans dvd
  have S : p=7 ∧ τ=12 ∧ σ=12 := by
    interval_cases p
    all_goals try (norm_num [Nat.prime_def_lt] at hp)
    all_goals
      rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      all_goals first | decide | exact False.elim ((by decide : ¬ _) B)
  obtain ⟨rfl,rfl,rfl⟩ := S
  have WL : 7≤ w := by omega
  have WU : w≤ 9 := by
    by_contra! K
    have V : (2:ℤ)^10∣constTerm 7 12 12 := (pow_dvd_pow _ K).trans dvd
    exact (by decide : ¬(2:ℤ)^10∣constTerm 7 12 12) V
  exact ⟨rfl,rfl,rfl,WL,WU⟩

end A056777.SquarefreePrefix
end

section
namespace A056777.SquarefreePrefix
open ArithmeticFunction

theorem squarefree_products {m : ℕ} (hm : 0< m)
    (F : ∀ r∈m.primeFactors, m.factorization r=1) :
    m=(∏ r∈m.primeFactors,r) ∧ m.totient=(∏ r∈m.primeFactors,(r-1)) ∧
      (ArithmeticFunction.sigma 1) m=(∏ r∈m.primeFactors,(r+1)) := by
  constructor
  · have H := Nat.prod_factorization_pow_eq_self hm.ne'
    change (∏ r∈m.primeFactors,r^(m.factorization r))=m at H
    nth_rw 1 [←H]
    symm
    apply Finset.prod_congr rfl
    intro r rr
    rw [F r rr,pow_one]
  constructor
  · rw [Nat.totient_eq_prod_factorization hm.ne']
    change (∏ r∈m.primeFactors,r^(m.factorization r-1)*(r-1))=_
    apply Finset.prod_congr rfl
    intro r rr
    simp [F r rr]
  · have H := ArithmeticFunction.IsMultiplicative.multiplicative_factorization (ArithmeticFunction.sigma 1) isMultiplicative_sigma hm.ne'
    change (ArithmeticFunction.sigma 1) m=∏ r∈m.primeFactors, (ArithmeticFunction.sigma 1) (r^(m.factorization r)) at H
    rw [H]
    apply Finset.prod_congr rfl
    intro r rr
    rw [F r rr,pow_one]
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (sigma_one_apply_prime_pow (i:=1) (Nat.prime_of_mem_primeFactors rr))

theorem squarefree_length {m : ℕ} (F : ∀ r∈m.primeFactors, m.factorization r=1) :
    m.primeFactorsList.length=m.primeFactors.card := by
  have E : excessExp m=0 := by
    unfold excessExp
    apply Finset.sum_eq_zero
    intro r rr
    simp [F r rr]
  have H := excess_exp_add_card (m:=m)
  omega

theorem prime_seven_case {p q m : ℕ} {δ τ σ : ℚ}
    (hp : p.Prime) (hq : q.Prime) (p5 : 5≤ p) (q5 : 5≤ q) (hm : 0< m) (odd : Odd m)
    (pq : (p^2).Coprime q) (cop : (p^2*q).Coprime m)
    (many : 6≤ m.primeFactorsList.length) (F : ∀ r∈m.primeFactors, m.factorization r=1)
    (G : (m:ℚ)=(p:ℚ)^2*q+δ)
    (T : (m.totient:ℚ)=((p^2*q).totient:ℚ)+τ)
    (Y : ((ArithmeticFunction.sigma 1) m:ℚ)=((ArithmeticFunction.sigma 1) (p^2*q):ℚ)+σ)
    (mode : (δ=12 ∧ τ=12 ∧ σ=12) ∨ (δ=-12 ∧ τ=-12 ∧ σ=-12) ∨
      (δ=6 ∧ τ=12 ∧ σ=4) ∨ (δ=-6 ∧ τ=-12 ∧ σ=-4)) :
    p=7 ∧ δ=12 ∧ τ=12 ∧ σ=12 ∧ 7≤ m.primeFactors.card ∧ m.primeFactors.card≤ 9 ∧
      (∀ r∈m.primeFactors, 19≤ r) ∧ 7*m.totient+282=6*m ∧
      49*(ArithmeticFunction.sigma 1) m=57*m+2697 := by
  have len := squarefree_length (m:=m) F
  have w6 : 6≤ m.primeFactors.card := by omega
  have ⟨_,_,ub,each⟩ := square_endpoint_both_modes_singleton_band hp hq p5 q5 hm odd pq cop (by omega) many G T Y mode
  let P := (p:ℚ)
  let Q := (q:ℚ)
  let M := (m:ℚ)
  have PP : 5≤ P := by dsimp [P]; exact_mod_cast p5
  have P0 : 0< P := by linarith
  have M0 : 0< M := by dsimp [M]; exact_mod_cast hm
  have P2 : 25≤ P^2 := by nlinarith only [PP,sq_nonneg (P-5)]
  have TN : ((p^2*q).totient:ℚ)=P*(P-1)*(Q-1) := by
    unfold P Q
    rw [Nat.totient_mul pq,Nat.totient_prime_pow hp (by decide),Nat.totient_prime hq]
    norm_num only [Nat.reduceSub,pow_one]
    push_cast [Nat.cast_sub hp.one_le,Nat.cast_sub hq.one_le] <;> ring
  have sq : (ArithmeticFunction.sigma 1) q=q+1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using (sigma_one_apply_prime_pow (i:=1) hq)
  have SN : ((ArithmeticFunction.sigma 1) (p^2*q):ℚ)=(P^2+P+1)*(Q+1) := by
    unfold P Q
    rw [isMultiplicative_sigma.map_mul_of_coprime pq,sigma_one_apply_prime_pow (i:=2) hp,sq]
    norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add]
    push_cast
    ring
  have W : 0≤ P*(δ-τ)+6*P := by
    have H : -6≤δ-τ := by
      rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> norm_num
    have L := mul_le_mul_of_nonneg_left H P0.le
    linarith only [L]
  have δU : δ≤ 12 := by
    rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> norm_num
  have E : P*(M-(m.totient:ℚ))-M=P^2*(P-1)+P*(δ-τ)-δ := by
    change (m:ℚ)=P^2*Q+δ at G
    unfold M
    rw [G,T,TN]
    ring
  have E0 : 0≤ P*(M-(m.totient:ℚ))-M := by
    have H := mul_le_mul P2 (show (4:ℚ)≤ P-1 by linarith) (by decide : (0:ℚ)≤ 4) (by positivity)
    have J := mul_nonneg (show 0≤ P-5 by linarith) (show 0≤ 4*P+14 by positivity)
    nlinarith only [E,W,δU,H,J]
  have lb : P⁻¹≤ normDeficit m := by
    have J := mul_le_mul_of_nonneg_left (sub_nonneg.mp E0) (inv_nonneg.mpr P0.le)
    rw [←mul_assoc,inv_mul_cancel₀ P0.ne',one_mul] at J
    have H := (le_div_iff₀ M0).mpr J
    unfold normDeficit
    change P⁻¹≤ 1-(m.totient:ℚ)/M
    have M1 : (M-(m.totient:ℚ))/M=1-(m.totient:ℚ)/M := by rw [sub_div,div_self M0.ne']
    rwa [M1] at H
  have count := squarefree_singleton_band_many hp.pos hm F lb ub
  obtain ⟨_,TP,SP⟩ := squarefree_products hm F
  have odd_r {r : ℕ} (rr : r∈m.primeFactors) : r%2=1 := by
    have rd := Nat.dvd_of_mem_primeFactors rr
    have RP := Nat.prime_of_mem_primeFactors rr
    have R2 : r≠2 := by
      intro h
      rw [h] at rd
      have H := Nat.odd_iff.mp odd
      omega
    exact Nat.odd_iff.mp (RP.odd_of_ne_two R2)
  have tdiv : 2^m.primeFactors.card∣m.totient := by
    rw [TP,←Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro r rr
    have H := odd_r rr
    omega
  have sdiv : 2^m.primeFactors.card∣(ArithmeticFunction.sigma 1) m := by
    rw [SP,←Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro r rr
    have H := odd_r rr
    omega
  have handle {τI σI : ℤ} (Ht : τ=(τI:ℚ)) (Hs : σ=(σI:ℚ)) (Hδ : δ=τ ∨ δ=τ/2)
      (modeI : (τI=12 ∧ σI=12) ∨ (τI=-12 ∧ σI=-12) ∨ (τI=12 ∧ σI=4) ∨ (τI=-12 ∧ σI=-4)) :
      p=7 ∧ τ=12 ∧ σ=12 ∧ 7≤ m.primeFactors.card ∧ m.primeFactors.card≤ 9 := by
    have TX : (m.totient:ℤ)=(p:ℤ)*((p:ℤ)-1)*((q:ℤ)-1)+τI := by
      rw [TN,Ht] at T
      dsimp [P,Q] at T
      exact_mod_cast T
    have SX : ((ArithmeticFunction.sigma 1) m:ℤ)=((p:ℤ)^2+p+1)*((q:ℤ)+1)+σI := by
      rw [SN,Hs] at Y
      dsimp [P,Q] at Y
      exact_mod_cast Y
    have TI : (2:ℤ)^m.primeFactors.card∣(m.totient:ℤ) := by exact_mod_cast tdiv
    have SI : (2:ℤ)^m.primeFactors.card∣((ArithmeticFunction.sigma 1) m:ℤ) := by exact_mod_cast sdiv
    have J := dvd_sub (dvd_mul_of_dvd_right TI ((p:ℤ)^2+p+1)) (dvd_mul_of_dvd_right SI ((p:ℤ)*((p:ℤ)-1)))
    have E : ((p:ℤ)^2+p+1)*(m.totient:ℤ)-(p:ℤ)*((p:ℤ)-1)*((ArithmeticFunction.sigma 1) m:ℤ)=
        constTerm p τI σI := by rw [TX,SX]; unfold constTerm; ring
    rw [E] at J
    obtain ⟨a,b,c,d,e⟩ := squarefree_modular_cut hp p5 w6 count modeI J
    exact ⟨a,by rw [Ht,b]; norm_num,by rw [Hs,c]; norm_num,d,e⟩
  have S : p=7 ∧ τ=12 ∧ σ=12 ∧ 7≤ m.primeFactors.card ∧ m.primeFactors.card≤ 9 := by
    rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact handle (τI:=12) (σI:=12) (by norm_num) (by norm_num) (Or.inl rfl) (by norm_num)
    · exact handle (τI:=-12) (σI:=-12) (by norm_num) (by norm_num) (Or.inl rfl) (by norm_num)
    · exact handle (τI:=12) (σI:=4) (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num)
    · exact handle (τI:=-12) (σI:=-4) (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num)
  obtain ⟨rfl,rfl,rfl,lw,uw⟩ := S
  have HD : δ=12 := by
    rcases mode with ⟨A,_,_⟩|⟨_,A,_⟩|⟨_,_,A⟩|⟨_,A,_⟩ <;> first | exact A | norm_num at A
  subst δ
  refine ⟨rfl,rfl,rfl,rfl,lw,uw,?_,?_,?_⟩
  · intro r hr
    have H := each r hr (F r hr)
    have H' := odd_r hr
    by_contra! R
    have R17 : r≤ 17 := by omega
    have J := Nat.pow_le_pow_left R17 2
    norm_num at H J
    omega
  · have J : (7:ℚ)*(m.totient:ℚ)+282=6*(m:ℚ) := by
      rw [T,TN,G]
      dsimp [P,Q]
      ring
    exact_mod_cast J
  · have J : (49:ℚ)*((ArithmeticFunction.sigma 1) m:ℚ)=57*(m:ℚ)+2697 := by
      rw [Y,SN,G]
      dsimp [P,Q]
      ring
    exact_mod_cast J

end A056777.SquarefreePrefix
end

section
namespace A056777.SquarefreePrefix

private def fprod (l : List ℕ) := (l.map (· - 1)).prod
private def sprod (l : List ℕ) := (l.map (· + 1)).prod

private theorem list_product_ratio (l : List ℕ) (H : ∀ r∈l, 1≤ r) :
    (0:ℚ)< l.prod ∧
    ((fprod l:ℚ)/l.prod)=(l.map (fun r : ℕ => 1-(r:ℚ)⁻¹)).prod ∧
    ((fprod l:ℚ)*(sprod l:ℚ)/(l.prod:ℚ)^2)=(l.map (fun r : ℕ => 1-((r:ℚ)⁻¹)^2)).prod := by
  induction l with
  | nil => norm_num [fprod,sprod]
  | cons r l ih =>
    obtain ⟨L0,E,T⟩ := ih (fun s ss => H s (by simp [ss]))
    have r1 := H r (by simp)
    have R0 : (0:ℚ)< r := by exact_mod_cast (show 0< r by omega)
    have s1 : (0:ℚ)<(r:ℚ)*(l.prod:ℚ) := mul_pos R0 L0
    simp only [fprod,sprod,List.map_cons,List.prod_cons] at *
    push_cast only [Nat.cast_mul,Nat.cast_sub r1,Nat.cast_add,Nat.cast_one]
    refine ⟨s1,?_,?_⟩
    · rw [←E]
      field_simp [R0.ne',L0.ne'] <;> ring
    · rw [←T]
      field_simp [R0.ne',L0.ne'] <;> ring

private theorem clipped_prod {l : List ℚ} (H : ∀ x∈l, 0≤ x ∧ x≤ 1) :
    0≤(l.map (1-·)).prod ∧ (l.map (1-·)).prod≤ 1 ∧ 1-l.sum≤(l.map (1-·)).prod := by
  induction l with
  | nil => norm_num
  | cons a l ih =>
    obtain ⟨a0,a1⟩ := H a (by simp)
    obtain ⟨z0,z1,b⟩ := ih (fun x xx => H x (by simp [xx]))
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    refine ⟨mul_nonneg (sub_nonneg.mpr a1) z0,?_,?_⟩
    · linarith only [mul_nonneg a0 z0,z1]
    · have J := mul_le_mul_of_nonneg_left z1 a0
      nlinarith only [J,b]

private theorem sum_const_bound {l : List ℚ} {a : ℚ} (H : ∀ x∈l, x≤ a) :
    l.sum≤ a*l.length := by
  induction l with
  | nil => simp
  | cons r l ih =>
    have B := H r (by simp)
    have J := ih (fun x xx => H x (by simp [xx]))
    simp only [List.length_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
    linarith only [J,B]

theorem tail_product_bounds {l : List ℕ} {r : ℕ} (r1 : 1≤ r)
    (H : ∀ s∈l, r≤ s) :
    let K := (l.length:ℚ)
    let T := ((fprod l:ℚ)/l.prod)
    let Z := ((fprod l:ℚ)*(sprod l:ℚ)/(l.prod:ℚ)^2)
    0≤ T ∧ T≤ 1 ∧ 1-K/r≤ T ∧ 0≤ Z ∧ Z≤ 1 ∧ 1-K/(r:ℚ)^2≤ Z := by
  obtain ⟨L0,T,Z⟩ := list_product_ratio l (fun s hr => r1.trans (H s hr))
  let a := (r:ℚ)⁻¹
  have R1 : (1:ℚ)≤ r := by exact_mod_cast r1
  have a0 : 0≤ a := by dsimp [a]; positivity
  have a1 : a≤ 1 := inv_le_one_of_one_le₀ R1
  have unit {s : ℕ} (hr : s∈l) :
      0≤(s:ℚ)⁻¹ ∧ (s:ℚ)⁻¹≤ a := by
    refine ⟨by positivity,?_⟩
    exact inv_anti₀ (by linarith) (by exact_mod_cast H s hr)
  let L := l.map (fun s : ℕ => (s:ℚ)⁻¹)
  let S := l.map (fun s : ℕ => ((s:ℚ)⁻¹)^2)
  have LH : ∀ x∈L, 0≤ x ∧ x≤ a := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
    exact unit hs
  have SH : ∀ x∈S, 0≤ x ∧ x≤ a^2 := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
    have H := unit hs
    exact ⟨by positivity,pow_le_pow_left₀ H.1 H.2 2⟩
  have a21 := pow_le_one₀ a0 a1 (n:=2)
  obtain ⟨t0,t1,tb⟩ := clipped_prod (fun x hx => ⟨(LH x hx).1,(LH x hx).2.trans a1⟩)
  obtain ⟨z0,z1,zb⟩ := clipped_prod (fun x hx => ⟨(SH x hx).1,(SH x hx).2.trans a21⟩)
  have tK := sum_const_bound (fun x hx => (LH x hx).2)
  have zK := sum_const_bound (fun x hx => (SH x hx).2)
  have TL : (L.map (1-·)).prod = (fprod l:ℚ)/l.prod := by rw [T]; simp [L,List.map_map,Function.comp_def]
  have ZL : (S.map (1-·)).prod = (fprod l:ℚ)*(sprod l:ℚ)/(l.prod:ℚ)^2 := by
    rw [Z]; simp [S,List.map_map,Function.comp_def]
  rw [TL] at t0 t1 tb
  rw [ZL] at z0 z1 zb
  have TE : a*(L.length:ℚ)=(l.length:ℚ)/r := by simp [L,a,div_eq_mul_inv,mul_comm]
  have ZE : a^2*(S.length:ℚ)=(l.length:ℚ)/(r:ℚ)^2 := by simp [S,a,inv_pow,div_eq_mul_inv,mul_comm]
  rw [TE] at tK
  rw [ZE] at zK
  exact ⟨t0,t1,by linarith only [tK,tb],z0,z1,by linarith only [zK,zb]⟩

theorem seven_product_window {m M F S : ℕ} (hm : 7043< m) (M0 : 0< M) (Mlo : M≤ m)
    (T : 7*F+282=6*m) (Y : 49*S=57*m+2697) :
    let X := 1-(F:ℚ)*(S:ℚ)/(m:ℚ)^2
    (1/343:ℚ)-1/M< X ∧ X< 1/343 := by
  let A := (m:ℚ)
  let B := (M:ℚ)
  let X := 1-(F:ℚ)*(S:ℚ)/(m:ℚ)^2
  have A0 : 0< A := by dsimp [A]; exact_mod_cast (show 0< m by omega)
  have A7 : 7043< A := by dsimp [A]; exact_mod_cast hm
  have B0 : 0< B := by dsimp [B]; exact_mod_cast M0
  have BA : B≤ A := by dsimp [A,B]; exact_mod_cast Mlo
  have U : 7*(F:ℚ)+282=6*A := by dsimp [A]; exact_mod_cast T
  have V : 49*(S:ℚ)=57*A+2697 := by dsimp [A]; exact_mod_cast Y
  have E : X=1/343-108/(343*A)+760554/(343*A^2) := by
    have T' : (F:ℚ)=(6*A-282)/7 := by linarith only [U]
    have Y' : (S:ℚ)=(57*A+2697)/49 := by linarith only [V]
    change 1-(F:ℚ)*(S:ℚ)/A^2=_
    rw [T',Y']
    field_simp [A0.ne']
    <;> ring
  have J : 760554/(343*A^2)<(108:ℚ)/(343*A) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    have W := mul_pos (show (0:ℚ)< A-7043 by linarith only [A7]) A0
    nlinarith only [W,A0]
  have B1 : (1:ℚ)/A≤ 1/B := div_le_div_of_nonneg_left (by norm_num) B0 BA
  have H := div_lt_div_of_pos_right (show (108/343:ℚ)< 1 by norm_num) A0
  have H' : (108:ℚ)/(343*A)< 1/B := by rw [← div_div]; exact H.trans_le B1
  change (1/343:ℚ)-1/B< X ∧ X< 1/343
  rw [E]
  constructor
  · have K : 0≤(760554:ℚ)/(343*A^2) := by positivity
    linarith only [H',K]
  · linarith only [J]

end A056777.SquarefreePrefix
end

section
namespace A056777.SquarefreePrefix

private theorem prod_tail_lower {r : ℕ} {l : List ℕ}
    (tail : ∀ s∈l, r≤ s) : r^l.length≤ l.prod := by
  induction l with
  | nil => simp
  | cons z zs ih =>
    simp only [List.length_cons,List.prod_cons,pow_succ']
    exact Nat.mul_le_mul (tail z (by simp)) (ih (fun t ht => tail t (by simp [ht])))

theorem prefix_prune_inequalities {M A B H r : ℕ} {l : List ℕ}
    (M0 : 0< M) (A0 : 0< A) (B0 : 0< B) (r19 : 19≤ r)
    (pref : B*H≤ A^2) (tail : ∀ s∈l, r≤ s)
    (m0 : 7043< A*l.prod) (ml : M≤ A*l.prod)
    (T : 7*(B*fprod l)+282=6*(A*l.prod))
    (Y : 49*(H*sprod l)=57*(A*l.prod)+2697) :
    342*A*A< 343*B*H ∧
    (2≤ l.length → 6*A≤ 7*B) ∧
    (0< l.length → 6*A< 7*B → r*(7*B-6*A)< 7*B*l.length) ∧
    (((343*B*H-342*A*A)*M)> 343*A*A →
       r^2*((343*B*H-342*A*A)*M-343*A*A)< 343*A*A*M*l.length) := by
  let a := (A:ℚ)
  let b := (B:ℚ)
  let h := (H:ℚ)
  let c := (l.prod:ℚ)
  let f := (fprod l:ℚ)
  let s := (sprod l:ℚ)
  let d := (r:ℚ)
  let k := (l.length:ℚ)
  let M' := (M:ℚ)
  have a0 : 0< a := by dsimp [a]; exact_mod_cast A0
  have b0 : 0< b := by dsimp [b]; exact_mod_cast B0
  have h0 : 0≤ h := by dsimp [h]; positivity
  have d0 : 0< d := by dsimp [d]; exact_mod_cast (show 0< r by omega)
  have M0' : 0< M' := by dsimp [M']; exact_mod_cast M0
  have c0 : 0< c := by
    dsimp [c]
    have J : 0< l.prod := List.prod_pos (fun t tt => show 0< t from lt_of_lt_of_le (by omega) (tail t tt))
    exact_mod_cast J
  obtain ⟨ft0,ft1,ftb,zt0,zt1,ztb⟩ := tail_product_bounds (show 1≤ r by omega) tail
  change f/c≤ 1 at ft1
  change 1-k/d≤ f/c at ftb
  change f*s/c^2≤ 1 at zt1
  change 1-k/d^2≤ f*s/c^2 at ztb
  obtain ⟨xl,xu⟩ := seven_product_window m0 M0 ml T Y
  have TQ : 7*(b*f)+282=6*(a*c) := by dsimp [a,b,c,f]; exact_mod_cast T
  have XP : 1-((B*fprod l:ℕ):ℚ)*((H*sprod l:ℕ):ℚ)/((A*l.prod:ℕ):ℚ)^2=
      1-(b*h/a^2)*(f*s/c^2) := by
    push_cast only [Nat.cast_mul]
    change 1-(b*f)*(h*s)/(a*c)^2=_
    field_simp [a0.ne',c0.ne']
    <;> ring
  rw [XP] at xl xu
  have Z0 : 0≤ b*h/a^2 := by positivity
  have ZE : (b*h/a^2)*(f*s/c^2)≤ b*h/a^2 := mul_le_of_le_one_right Z0 zt1
  have BZ : (342/343:ℚ)< b*h/a^2 := by linarith only [xu,ZE]
  have Aineq := (lt_div_iff₀ (show 0< a^2 by positivity)).mp BZ
  have Aineq' : 342*(A:ℚ)*A< 343*(B:ℚ)*H := by dsimp [a,b,h] at Aineq; nlinarith only [Aineq]
  have AN : 342*A*A< 343*B*H := by exact_mod_cast Aineq'
  have ratio_b : b*h/a^2≤ 1 := by
    apply (div_le_iff₀ (show 0< a^2 by positivity)).mpr
    rw [one_mul]
    dsimp [a,b,h]
    exact_mod_cast pref
  refine ⟨AN,?_,?_,?_⟩
  · intro length
    have H := (div_le_iff₀ c0).mp ft1
    have U := mul_le_mul_of_nonneg_left H (show 0≤ 7*b by positivity)
    by_contra! q
    have J : (7:ℚ)*b≤ 6*a-1 := by
      dsimp [b,a]
      have N : 7*B+1≤ 6*A := by omega
      have N' : (7:ℚ)*B+1≤ 6*A := by exact_mod_cast N
      linarith only [N']
    have Prod := mul_le_mul_of_nonneg_right J c0.le
    have c361 : (361:ℚ)≤ c := by
      have Hn := prod_tail_lower tail
      have K := (Nat.pow_le_pow_left r19 2).trans ((Nat.pow_le_pow_right (by omega) length).trans Hn)
      norm_num at K
      dsimp [c]
      exact_mod_cast K
    nlinarith only [Prod,U,TQ,c361]
  · intro len pos
    have BB : 6*A≤ 7*B := pos.le
    have Bd := (le_div_iff₀ c0).mp ftb
    have J := mul_le_mul_of_nonneg_left Bd (show 0≤ 7*b by positivity)
    have W : (7*b-6*a)*c≤(7*b)*(k/d)*c-282 := by nlinarith only [J,TQ]
    have L : (7*b-6*a)<(7*b)*(k/d) := by
      apply lt_of_mul_lt_mul_right _ c0.le
      linarith only [W]
    have J := mul_lt_mul_of_pos_right L d0
    have I : k/d*d=k := div_mul_cancel₀ _ d0.ne'
    have V : d*(7*b-6*a)< 7*b*k := by nlinarith only [J,congrArg (fun z : ℚ => 7*b*z) I]
    dsimp [d,b,a,k] at V
    have P := BB
    exact_mod_cast (show (r:ℚ)*((7*B-6*A:ℕ):ℚ)< 7*(B:ℚ)*l.length by
      push_cast [Nat.cast_sub P]; exact V)
  · intro JN
    have W := mul_le_mul_of_nonneg_left ztb Z0
    have W' := mul_le_mul_of_nonneg_right ratio_b (show 0≤ k/d^2 by positivity)
    have E : b*h/a^2-342/343-1/M'< k/d^2 := by
      change 1/343-1/M'< 1-(b*h/a^2)*(f*s/c^2) at xl
      nlinarith only [W,W',xl]
    have E' : ((343*b*h-342*a^2)*M'-343*a^2)/(343*a^2*M')< k/d^2 := by
      have H : ((343*b*h-342*a^2)*M'-343*a^2)/(343*a^2*M')=
          b*h/a^2-342/343-1/M' := by field_simp [a0.ne',M0'.ne']
      rw [H]
      exact E
    have G := (div_lt_div_iff₀ (show 0< 343*a^2*M' by positivity) (show 0< d^2 by positivity)).mp E'
    have G' : d^2*((343*b*h-342*a*a)*M'-343*a*a)< 343*a*a*M'*k := by nlinarith only [G]
    dsimp [d,b,a,h,k,M'] at G'
    have PH : 342*A*A≤ 343*B*H := AN.le
    have PJ : 343*A*A≤(343*B*H-342*A*A)*M := JN.le
    exact_mod_cast (show (r:ℚ)^2*(((343*B*H-342*A*A)*M-343*A*A:ℕ):ℚ)< 343*(A:ℚ)*A*M*l.length by
      push_cast [Nat.cast_sub PH,Nat.cast_sub PJ]; exact G')

end A056777.SquarefreePrefix
end

section
namespace A056777.SquarefreePrefix

private def pool : List ℕ := [19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
  101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199]

-- true denotes that a possible solution survived, or that a guard refused to prune.
private def visit (M : ℕ) (k lo A B H : ℕ) : Bool :=
  if 343*B*H≤ 342*A*A then false else
  match k with
  | 0 => decide (7*B+282=6*A ∧ 49*H=57*A+2697)
  | 1 =>
      if 7*B≤ 6*A then
        -- F = 0 could only survive if 7B = 282. F < 0 is impossible if B is large.
        decide (7*B≤ 282)
      else
        let F := 7*B-6*A
        let N := 7*B-282
        if 7*B< 282 then false else
        let r := N/F
        if N%F=0 ∧ lo≤ r then
          decide (7*(B*(r-1))+282=6*(A*r) ∧ 49*(H*(r+1))=57*(A*r)+2697)
        else false
  | k+2 =>
      if 7*B< 6*A then false else
      if 7*B=6*A then true else
      let F := 7*B-6*A
      let E := 343*B*H-342*A*A
      let D := 343*A*A
      let J := E*M-D
      let U := (7*B*(k+2)-1)/F
      let V := if J=0 then U else min U (((D*M*(k+2)-1)/J).sqrt)
      if V≥ 200 then true else
        pool.any (fun r => if lo≤ r ∧ r≤ V then visit M (k+1) (r+1) (A*r) (B*(r-1)) (H*(r+1)) else false)
termination_by structural k

-- Lean's kernel evaluates all three exact searches, without residue-class prunes.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem no_survivor_seven : visit (19^7) 7 19 1 1 1=false := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem no_survivor_eight : visit (19^8) 8 19 1 1 1=false := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 15000000 in
theorem no_survivor_nine : visit (19^9) 9 19 1 1 1=false := by decide +kernel

end A056777.SquarefreePrefix
end

section
namespace A056777.SquarefreePrefix

set_option maxHeartbeats 4000000 in
private theorem pool_covers_table :
    ∀ x : Fin 200, 19≤ x.val → x.val.Prime → x.val∈pool := by decide +kernel

theorem visit_sound {M : ℕ} (MH : 0< M) {l : List ℕ}
    (sorted : l.Pairwise (· < ·)) (prime : ∀ r∈l, r.Prime) {lo A B H : ℕ}
    (lo19 : 19≤ lo) (lower : ∀ r∈l, lo≤ r)
    (A0 : 0< A) (B0 : 0< B) (pref : B*H≤ A^2)
    (m0 : 7043< A*l.prod) (ml : M≤ A*l.prod)
    (T : 7*(B*fprod l)+282=6*(A*l.prod))
    (Y : 49*(H*sprod l)=57*(A*l.prod)+2697) :
    visit M l.length lo A B H=true := by
  induction l generalizing lo A B H with
  | nil =>
    have tails : ∀ s∈([]:List ℕ), lo≤ s := by simp
    have e := (prefix_prune_inequalities MH A0 B0 lo19 pref tails m0 ml T Y).1
    simp [visit,not_le.mpr e,fprod,sprod] at *
    exact ⟨T,Y⟩
  | cons r l ih =>
    have rr : lo≤ r := lower r (by simp)
    have r19 : 19≤ r := lo19.trans rr
    have r0 : 0< r := by omega
    have tail : ∀ s∈r::l, r≤ s := fun s ss => by
      rcases List.mem_cons.mp ss with rfl|st
      · exact le_rfl
      · exact (List.pairwise_cons.mp sorted).1 s st |>.le
    obtain ⟨e,NP,tot,mom⟩ := prefix_prune_inequalities MH A0 B0 r19 pref tail m0 ml T Y
    cases l with
    | nil =>
      have T' : 7*B*(r-1)+282=6*A*r := by
        simpa [fprod,mul_assoc,mul_left_comm,mul_comm] using T
      have J : 7*B*r+282=6*A*r+7*B := by
        have L := congrArg (fun z : ℕ => 7*B*z) (Nat.sub_add_cancel (show 1≤ r by omega))
        rw [mul_add,mul_one] at L
        omega
      simp only [List.length_cons,List.length_nil,zero_add]
      rw [visit]
      simp only [if_neg (not_le.mpr e)]
      split
      · rename_i C
        have K := Nat.mul_le_mul_right r C
        exact decide_eq_true (by omega)
      · rename_i C
        split
        · rename_i N
          have K := Nat.mul_le_mul_right r (show 6*A≤ 7*B by omega)
          omega
        · rename_i N
          have P : 0< 7*B-6*A := by omega
          have K := Nat.sub_add_cancel (show 6*A≤ 7*B by omega)
          have L := congrArg (fun z : ℕ => z*r) K
          rw [add_mul] at L
          have EQ : 7*B-282=r*(7*B-6*A) := by
            have E : (7*B-6*A)*r=r*(7*B-6*A) := Nat.mul_comm _ _
            omega
          have Mod : (7*B-282)%(7*B-6*A)=0 := by rw [EQ]; simp
          have Div : (7*B-282)/(7*B-6*A)=r := by
            rw [EQ]
            exact Nat.mul_div_cancel r P
          simp only [Mod,Div,if_pos (show (0:ℕ)=0 ∧ lo≤ r from ⟨rfl,rr⟩)]
          rw [if_pos ⟨trivial,rr⟩]
          apply decide_eq_true
          exact ⟨by simpa [mul_assoc] using T',by simpa [sprod,mul_assoc] using Y⟩
    | cons s ks =>
      let j := ks.length
      have len : (r::s::ks).length=j+2 := rfl
      have hlen : 2≤(r::s::ks).length := by simp
      have C := NP hlen
      rw [len,visit]
      simp only [if_neg (not_le.mpr e),if_neg (not_lt.mpr C)]
      by_cases EQ : 7*B=6*A
      · simp [EQ]
      · simp only [if_neg EQ]
        let F := 7*B-6*A
        let E := 343*B*H-342*A*A
        let D := 343*A*A
        let J := E*M-D
        let U := (7*B*(j+2)-1)/F
        let V := if J=0 then U else min U (((D*M*(j+2)-1)/J).sqrt)
        change (if V≥ 200 then true else
          pool.any (fun t => if lo≤ t ∧ t≤ V then visit M (j+1) (t+1) (A*t) (B*(t-1)) (H*(t+1)) else false))=true
        by_cases VG : V≥ 200
        · simp [VG]
        rw [if_neg VG]
        have F0 : 0< F := by dsimp [F]; omega
        have Ru : r≤ U := by
          apply (Nat.le_div_iff_mul_le F0).mpr
          have P := tot (by omega) (by omega)
          rw [len] at P
          change r*F< 7*B*(j+2) at P
          omega
        have RV : r≤ V := by
          by_cases J0 : J=0
          · simpa [V,J0] using Ru
          · unfold V
            rw [if_neg J0]
            apply le_min Ru
            have jP : 0< J := Nat.pos_of_ne_zero J0
            have DJ : D< E*M := by dsimp [J] at jP; omega
            have W := mom DJ
            change r^2*J< D*M*(r::s::ks).length at W
            rw [len] at W
            rw [pow_two] at W
            exact Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le jP).mpr (by omega))
        have Rp : r.Prime := prime r (by simp)
        have rm : r∈pool := pool_covers_table ⟨r,by omega⟩ r19 Rp
        apply List.any_eq_true.mpr
        refine ⟨r,rm,?_⟩
        simp only [if_pos (show lo≤ r ∧ r≤ V from ⟨rr,RV⟩)]
        have AB : (B*(r-1))*(H*(r+1))≤(A*r)^2 := by
          have Hh := congrArg (fun z : ℕ => z*(r+1)) (Nat.sub_add_cancel (show 1≤ r by omega))
          have K : (r-1)*(r+1)≤ r^2 := by nlinarith only [Hh]
          calc
            _ = (B*H)*((r-1)*(r+1)) := by ring
            _ ≤ A^2*r^2 := Nat.mul_le_mul pref K
            _ = _ := by ring
        have L19 : 19≤ r+1 := by omega
        have L' : ∀ t∈s::ks, r+1≤ t := fun t ht => by
          have R := (List.pairwise_cons.mp sorted).1 _ ht
          omega
        have I := ih (List.pairwise_cons.mp sorted).2 (fun t ht => prime t (by simp [ht]))
          L19 L' (Nat.mul_pos A0 r0) (Nat.mul_pos B0 (by omega)) AB
          (by simpa [mul_assoc] using m0) (by simpa [mul_assoc] using ml)
          (by simpa [fprod,mul_assoc] using T) (by simpa [sprod,mul_assoc] using Y)
        have klen : (s::ks).length=j+1 := rfl
        rwa [klen] at I

end A056777.SquarefreePrefix
end

section
namespace A056777.SquarefreePrefix
open ArithmeticFunction

theorem no_long_squarefree_partner {p q m : ℕ} {δ τ σ : ℚ}
    (hp : p.Prime) (hq : q.Prime) (p5 : 5≤ p) (q5 : 5≤ q) (hm : 0< m) (odd : Odd m)
    (pq : (p^2).Coprime q) (cop : (p^2*q).Coprime m)
    (many : 6≤ m.primeFactorsList.length) (F : ∀ r∈m.primeFactors, m.factorization r=1)
    (G : (m:ℚ)=(p:ℚ)^2*q+δ)
    (T : (m.totient:ℚ)=((p^2*q).totient:ℚ)+τ)
    (Y : ((ArithmeticFunction.sigma 1) m:ℚ)=((ArithmeticFunction.sigma 1) (p^2*q):ℚ)+σ)
    (mode : (δ=12 ∧ τ=12 ∧ σ=12) ∨ (δ=-12 ∧ τ=-12 ∧ σ=-12) ∨
      (δ=6 ∧ τ=12 ∧ σ=4) ∨ (δ=-6 ∧ τ=-12 ∧ σ=-4)) :
    False := by
  obtain ⟨_,_,_,_,w7,w9,r19,TX,SX⟩ :=
    prime_seven_case hp hq p5 q5 hm odd pq cop many F G T Y mode
  let l := m.primeFactorsList
  have E : l.toFinset=m.primeFactors := by
    ext x
    exact List.mem_toFinset.trans Nat.mem_primeFactors_iff_mem_primeFactorsList.symm
  have N : l.Nodup := by
    apply List.nodup_iff_count_le_one.mpr
    intro r
    by_cases hr : r∈l
    · have R := F r (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hr)
      rw [show l.count r=m.factorization r from Nat.primeFactorsList_count_eq,R]
    · simp [List.count_eq_zero_of_not_mem hr]
  have sort : l.Pairwise (· < ·) :=
    ((Nat.primeFactorsList_sorted m).pairwise.and N).imp (fun H => lt_of_le_of_ne H.1 H.2)
  have Prime : ∀ r∈l, r.Prime := fun r hr => Nat.prime_of_mem_primeFactors (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hr)
  have R19 : ∀ r∈l, 19≤ r := fun r hr => r19 r (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hr)
  have Len : l.length=m.primeFactors.card := squarefree_length F
  have Mprod : l.prod=m := Nat.prod_primeFactorsList hm.ne'
  obtain ⟨_,TP,SP⟩ := squarefree_products hm F
  have TF : fprod l=m.totient := by
    rw [TP,←E,List.prod_toFinset _ N]
    rfl
  have SF : sprod l=(ArithmeticFunction.sigma 1) m := by
    rw [SP,←E,List.prod_toFinset _ N]
    rfl
  have LL {xs : List ℕ} (H : ∀ r∈xs, 19≤ r) : 19^xs.length≤ xs.prod := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.length_cons,List.prod_cons,pow_succ']
      exact Nat.mul_le_mul (H a (by simp)) (ih (fun r hr => H r (by simp [hr])))
  have low := LL R19
  have W7 : 7≤ l.length := by omega
  have W9 : l.length≤ 9 := by omega
  have Big : 7043< m := by
    have H := (Nat.pow_le_pow_right (by decide : 0<(19:ℕ)) W7).trans low
    rw [Mprod] at H
    exact (by decide : 7043<(19:ℕ)^7).trans_le H
  have certificate := visit_sound (M:=19^l.length) (by positivity) sort Prime (lo:=19)
    (A:=1) (B:=1) (H:=1) (by decide) R19 (by decide) (by decide) (by decide)
    (by simpa [Mprod] using Big) (by simpa using low)
    (by simpa [TF,Mprod] using TX) (by simpa [SF,Mprod] using SX)
  rcases show l.length=7 ∨ l.length=8 ∨ l.length=9 from by omega with h|h|h
  · rw [h,no_survivor_seven] at certificate
    contradiction
  · rw [h,no_survivor_eight] at certificate
    contradiction
  · rw [h,no_survivor_nine] at certificate
    contradiction

end A056777.SquarefreePrefix
end

section

namespace ReverseNear

private def deficit : List ℚ → ℚ
  | [] => 0
  | x :: xs => x + (1 - x) * deficit xs

private def defect : List (ℚ × ℚ) → ℚ
  | [] => 0
  | (_x,y) :: xs => y + (1-y) * defect xs

theorem deficit_mem (xs : List (ℚ × ℚ))
    (h : ∀ a ∈ xs, 0 ≤ a.1 ∧ a.1 ≤ 1) :
    0 ≤ deficit (xs.map Prod.fst) ∧ deficit (xs.map Prod.fst) ≤ 1 := by
  induction xs with
  | nil => simp [deficit]
  | cons a xs ih =>
    have ha := h a (by simp)
    obtain ⟨hl,hu⟩ := ih (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, deficit]
    constructor
    · exact add_nonneg ha.1 (mul_nonneg (sub_nonneg.mpr ha.2) hl)
    · nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hu)]

theorem defect_le_sq (xs : List (ℚ × ℚ))
    (h : ∀ a ∈ xs, 0 ≤ a.1 ∧ a.1 ≤ 1 ∧ 0 ≤ a.2 ∧ a.2 ≤ a.1 ^ 2) :
    defect xs ≤ deficit (xs.map Prod.fst) ^ 2 := by
  induction xs with
  | nil => norm_num [defect, deficit]
  | cons a xs ih =>
    rcases a with ⟨x,y⟩
    obtain ⟨hx0,hx1,hy0,hy⟩ := h (x,y) (by simp)
    have htail : ∀ a ∈ xs, 0 ≤ a.1 ∧ a.1 ≤ 1 ∧ 0 ≤ a.2 ∧ a.2 ≤ a.1 ^ 2 :=
      fun b hb => h b (by simp [hb])
    have hrec := ih htail
    let d := deficit (xs.map Prod.fst)
    have hd := deficit_mem xs (fun a ha => ⟨(htail a ha).1, (htail a ha).2.1⟩)
    change 0 ≤ d ∧ d ≤ 1 at hd
    change defect xs ≤ d ^ 2 at hrec
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
    have hd2 : d ^ 2 ≤ 1 := by nlinarith [mul_nonneg hd.1 (sub_nonneg.mpr hd.2)]
    change y + (1-y)*defect xs ≤ (x+(1-x)*d)^2
    calc
      _ ≤ y + (1-y)*d^2 := by
        gcongr
        linarith
      _ ≤ x^2 + (1-x^2)*d^2 := by
        have := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hd2)
        nlinarith only [this]
      _ ≤ _ := by
        have he : (x+(1-x)*d)^2 - (x^2 + (1-x^2)*d^2) = 2*x*(1-x)*d*(1-d) := by ring
        apply sub_nonneg.mp
        rw [he]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx0) (sub_nonneg.mpr hx1)) hd.1) (sub_nonneg.mpr hd.2)

theorem near_numeric (p : ℚ) (hp : 5 ≤ p) :
    1 / (p+2)^3 + (21 / (10*p*(p+1)))^2 < 1 / p^3 := by
  have hp0 : 0 < p := by linarith
  have hpp1 : 0 < p+1 := by positivity
  have hpp2 : 0 < p+2 := by positivity
  have hd : 0 < 100*p^3*(p+1)^2*(p+2)^3 := by positivity
  apply (mul_lt_mul_iff_left₀ hd).mp
  have h1 : (1 / (p+2)^3 + (21 / (10*p*(p+1)))^2) * (100*p^3*(p+1)^2*(p+2)^3) =
      100*p^3*(p+1)^2 + 441*p*(p+2)^3 := by field_simp; ring
  have h2 : (1/p^3) * (100*p^3*(p+1)^2*(p+2)^3) =
      100*(p+1)^2*(p+2)^3 := by field_simp
  rw [h1,h2]
  let t := p-5
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hpoly :
    100*(p+1)^2*(p+2)^3-(100*p^3*(p+1)^2+441*p*(p+2)^3) =
      28485 + 45402*t + 18668*t^2 + 2934*t^3 + 159*t^4 := by
    dsimp [t]
    ring
  apply sub_pos.mp
  rw [hpoly]
  positivity

theorem no_nearest_square (p m c : ℚ) (xs : List (ℚ × ℚ))
    (hp : 5 ≤ p) (hm : (p+2)^6 ≤ m) (hc : c ≤ (p+2)^3)
    (hxs : ∀ a ∈ xs, 0 ≤ a.1 ∧ a.1 ≤ 1 ∧ 0 ≤ a.2 ∧ a.2 ≤ a.1^2)
    (hdeficit : deficit ((1/(p+2),1/(p+2)^3) :: xs |> List.map Prod.fst) =
      1/p + c/(p*m))
    (hdefect : 1/p^3 < defect ((1/(p+2),1/(p+2)^3) :: xs)) : False := by
  have hp0 : 0 < p := by linarith
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  let d := deficit (xs.map Prod.fst)
  have hd0 : 0 ≤ d := (deficit_mem xs (fun a ha => ⟨(hxs a ha).1, (hxs a ha).2.1⟩)).1
  change 1/(p+2) + (1-1/(p+2))*d = 1/p + c/(p*m) at hdeficit
  have hr0 : 0 < p+2 := by positivity
  have hpp1 : 0 < p+1 := by positivity
  have hcur : c/(p*m) ≤ 1/(p*(p+2)^3) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hh := mul_le_mul_of_nonneg_right hc (show 0 ≤ p*(p+2)^3 by positivity)
    have hh' := mul_le_mul_of_nonneg_left hm hp0.le
    nlinarith only [hh,hh']
  have hb : (2 + 1/(p+2)^2)/(p*(p+1)) ≤ 21/(10*p*(p+1)) := by
    have hsmall : 1/(p+2)^2 ≤ (1:ℚ)/10 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
      nlinarith
    rw [show 21/(10*p*(p+1)) = (21:ℚ)/10/(p*(p+1)) by field_simp]
    exact div_le_div_of_nonneg_right (show 2 + 1/(p+2)^2 ≤ (21:ℚ) / 10 by linarith) (show 0 ≤ p*(p+1) by positivity)
  have hs : (1-1/(p+2))*((2+1/(p+2)^2)/(p*(p+1))) =
      1/p - 1/(p+2) + 1/(p*(p+2)^3) := by field_simp; ring
  have hcoef : 0 < 1-1/(p+2) := sub_pos.mpr ((div_lt_iff₀ hr0).2 (by linarith))
  have hd : d ≤ 21/(10*p*(p+1)) := by
    refine le_trans ?_ hb
    apply (mul_le_mul_iff_right₀ hcoef).mp
    rw [hs]
    linarith
  have hY : (1:ℚ)/(p+2)^3 ≤ 1 := (div_le_iff₀ (by positivity)).2 (by nlinarith)
  have hx := defect_le_sq xs hxs
  change 1/p^3 < 1/(p+2)^3 + (1-1/(p+2)^3) * defect xs at hdefect
  have hup : 1/(p+2)^3+(1-1/(p+2)^3)*defect xs ≤
    1/(p+2)^3+(21/(10*p*(p+1)))^2 := by
    apply add_le_add_right
    calc
      _ ≤ (1-1/(p+2)^3)*d^2 :=
        mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hY)
      _ ≤ d^2 := by
        have hmul := mul_nonneg (show 0 ≤ 1/(p+2)^3 by positivity) (sq_nonneg d)
        nlinarith only [hmul]
      _ ≤ _ := by gcongr
  linarith [near_numeric p hp]

theorem original_reverse_defect (p q n m fn sn fm sm : ℚ)
    (hp : 5 ≤ p) (hq : 0 < q) (hm : 0 < m)
    (hn : n = p^2*q) (hfn : fn = p*(p-1)*(q-1))
    (hsn : sn = (p^2+p+1)*(q+1))
    (hgap : n = m+12) (hf : fn = fm+12) (hs : sn = sm+12) :
    1/p^3 < 1-fm*sm/m^2 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  have hK : 0 ≤ fn+sn-2*n := by
    rw [hn,hfn,hsn]
    linarith only [hp0, hq, show p*(p-1)*(q-1)+(p^2+p+1)*(q+1)-2*(p^2*q)=2*p+q+1 by ring]
  have hdiff : m^2-fm*sm = n^2-fn*sn+12*(fn+sn-2*n) := by
    rw [hgap,hf,hs]
    ring
  have hnX : n^2-fn*sn = p*q^2+p^4-p := by
    rw [hn,hfn,hsn]
    ring
  have hnp : n^2 < p^3*(m^2-fm*sm) := by
    rw [hdiff,hnX,hn]
    have hn0 := mul_nonneg (show 0 ≤ p^3 by positivity) hK
    have hu : 0 < p^4-p := by
      have hh := mul_pos hp1 (show 0 < p^2+p+1 by positivity)
      have hh2 := mul_pos hp0 hh
      nlinarith only [hh2]
    have hv := mul_pos (show 0 < p^3 by positivity) hu
    rw [hn] at hn0
    nlinarith only [hn0,hv]
  have hms : m^2 ≤ n^2 := by rw [hgap]; nlinarith only [hm]
  have ht := lt_of_le_of_lt hms hnp
  rw [show 1-fm*sm/m^2 = (m^2-fm*sm)/m^2 by field_simp]
  exact (div_lt_div_iff₀ (by positivity) (by positivity)).2 (by simpa [mul_comm] using ht)


theorem square_prime_gap (p r : ℤ)
    (hp : 5 ≤ p) (hr : p ≤ r) (ho : Odd r) (hpar : Even (r-p))
    (hdiv : r ∣ p^2-3*p+6) :
    2*p ≤ (r-p)^2+(r-p)+6 := by
  let t := r-p
  have ht : 0 ≤ t := sub_nonneg.mpr hr
  have he : r*(r-2*t-3)+(t^2+3*t+6)=p^2-3*p+6 := by dsimp [t]; ring
  have hv : r ∣ t^2+3*t+6 := by
    have hh := dvd_sub hdiv (dvd_mul_right r (r-2*t-3))
    rw [← he, add_sub_cancel_left] at hh
    exact hh
  obtain ⟨j,hj⟩ := hv
  have hr0 : 0 < r := by omega
  have hpos : 0 < t^2+3*t+6 := by nlinarith
  have hj0 : 0 < j := by
    by_contra! hle
    have h := mul_nonpos_of_nonneg_of_nonpos hr0.le hle
    omega
  have hj2 : 2 ≤ j := by
    by_contra! hn
    have hj1 : j = 1 := by omega
    rw [hj1, mul_one] at hj
    obtain ⟨v,hv⟩ := hpar
    obtain ⟨u,hu⟩ := ho
    change t = v+v at hv
    have heven : t^2+3*t+6 = 2*(2*v^2+3*v+3) := by rw [hv]; ring
    omega
  have hlo := mul_le_mul_of_nonneg_left hj2 hr0.le
  rw [← hj] at hlo
  change 2*p ≤ t^2+t+6
  dsimp [t] at * 
  linarith

end ReverseNear
end

section

namespace ReverseBounds

theorem error_bound (p m : ℚ) (hp : 5 ≤ p) (hm : (p+2)^6 ≤ m) :
    1 + ((24+12*p)*m + (p^7+23*p^4+12*p^3+144*p+144))/m^2
      ≤ 1+1/p^2 := by
  let a := 24+12*p
  let b := p^7+23*p^4+12*p^3+144*p+144
  let t := p-5
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hp0 : 0 < p := by linarith
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have ha0 : 2*p^2*a ≤ (p+2)^6 := by
    have eq : (p+2)^6-2*p^2*a =
      t^6 + 42*t^5 + 735*t^4 + 6836*t^3 + 35607*t^2 + 98562*t + 113449 := by
      dsimp [a,t]; ring
    apply sub_nonneg.mp
    rw [eq]
    positivity
  have hb0 : 2*p^2*b ≤ (p+2)^12 := by
    have eq : (p+2)^12-2*p^2*b =
      t^12 + 84*t^11 + 3234*t^10 + 75458*t^9 + 1188405*t^8 + 13309344*t^7 + 108686630*t^6 + 652087152*t^5 + 2852771145*t^4 + 8875047252*t^3 + 18637275576*t^2 + 23719927686*t + 13836544001 := by
      dsimp [b,t]; ring
    apply sub_nonneg.mp
    rw [eq]
    positivity
  have ha1 := mul_le_mul_of_nonneg_right (le_trans ha0 hm) hm0.le
  have hb1 := le_trans hb0 (show (p+2)^12 ≤ m^2 by
    rw [show (p+2)^12 = ((p+2)^6)^2 by ring]
    gcongr)
  have hc : (a*m+b)*p^2 ≤ m^2 := by nlinarith only [ha1,hb1]
  apply add_le_add_right
  exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by simpa [mul_comm,a,b] using hc)


theorem cauchy_filters (p r k d s X : ℚ)
    (hp : 5 ≤ p) (hr : p+4 ≤ r) (hk : 0 ≤ k)
    (hd : (r-p)/(p*r) ≤ d)
    (hds : d^2 ≤ k*s)
    (hs : s*(1-X) ≤ X-1/r^3)
    (hX : p^3*X ≤ 1+1/p^2) :
    p*(r-p) ≤ 4*k*r ∧ 7*p^3*(r-p)^2 ≤ 8*k*(p^2+1)*r^2 := by
  let x := (r-p)/r
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hx0 : 0 < x := div_pos (by linarith) hr0
  have hx1 : x ≤ 1 := by dsimp [x]; apply (div_le_iff₀ hr0).2; linarith
  have hpx : 1/p^2 ≤ x/2 := by
    have hh : (2:ℚ) ≤ p^2*x := by
      change 2 ≤ p^2*((r-p)/r)
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hr0).2
      have ha := mul_nonneg (show 0 ≤ r-p-4 by linarith) (show 0 ≤ p^2-2 by nlinarith)
      nlinarith
    apply (div_le_iff₀ (by positivity : 0 < p^2)).2
    nlinarith only [hh]
  have hSmall : X ≤ 1/8 := by
    have h1 : (1:ℚ)/p^2 ≤ 1 := (div_le_iff₀ (by positivity)).2 (by nlinarith)
    have h2 : (2:ℚ) ≤ p^3 / 8 := by
      have hh := mul_nonneg (show 0 ≤ p-5 by linarith) (show 0 ≤ p^2+5*p+25 by positivity)
      nlinarith only [hh]
    have h3 := le_trans hX (le_trans (show 1+1/p^2 ≤ 2 by linarith) h2)
    apply (mul_le_mul_iff_right₀ (show 0 < p^3 by positivity)).mp
    linarith only [h3]
  have hdx : x/p ≤ d := by
    dsimp [x]
    rw [div_div]
    simpa [mul_comm] using hd
  have hd2 : (x/p)^2 ≤ d^2 := by gcongr
  have ha := mul_le_mul_of_nonneg_right (le_trans hd2 hds) (show 0 ≤ 1-X by linarith)
  have hb := mul_le_mul_of_nonneg_left hs hk
  have hc : (x/p)^2*(1-X) ≤ k*(X-1/r^3) := by nlinarith only [ha,hb]
  have hd7 := mul_le_mul_of_nonneg_left (show 7/8 ≤ 1-X by linarith) (sq_nonneg (x/p))
  have hg1 : (x/p)^2*(7/8) ≤ k*(X-1/r^3) := le_trans hd7 hc
  have hg2 := mul_le_mul_of_nonneg_right hg1 (show 0 ≤ p^3 by positivity)
  have hNormalize : p^3/r^3 = (1-x)^3 := by dsimp [x]; field_simp; ring
  have hbase : 7/8*p*x^2 ≤ k*(p^3*X-(1-x)^3) := by
    rw [← hNormalize]
    calc
      _ = (x/p)^2*(7/8)*p^3 := by field_simp
      _ ≤ k*(X-1/r^3)*p^3 := hg2
      _ = _ := by ring
  have h3x : 1-(1-x)^3 ≤ 3*x := by
    have hh := mul_nonneg (sq_nonneg x) (show 0 ≤ 3-x by linarith)
    nlinarith only [hh]
  have hu1 : p^3*X-(1-x)^3 ≤ 7/2*x := by linarith only [hX,hpx,h3x]
  have hpre := le_trans hbase (mul_le_mul_of_nonneg_left hu1 hk)
  have hlinear : p*x ≤ 4*k := by
    by_contra! hContra
    have hContra' := mul_lt_mul_of_pos_right hContra hx0
    nlinarith only [hpre,hContra']
  have hu2 : p^3*X-(1-x)^3 ≤ 1+1/p^2 := by
    have hh : 0 ≤ (1-x)^3 := by positivity
    linarith only [hX,hh]
  have hsq := le_trans hbase (mul_le_mul_of_nonneg_left hu2 hk)
  constructor
  · have hl := mul_le_mul_of_nonneg_right hlinear hr0.le
    dsimp [x] at hl
    have eq : p*((r-p)/r)*r = p*(r-p) := by field_simp
    rwa [eq] at hl
  · have hh := mul_le_mul_of_nonneg_right hsq (show 0 ≤ 8*p^2*r^2 by positivity)
    dsimp [x] at hh
    calc
      _ = 7/8*p*((r-p)/r)^2*(8*p^2*r^2) := by field_simp
      _ ≤ k*(1+1/p^2)*(8*p^2*r^2) := hh
      _ = _ := by field_simp


theorem project_p_upper (p t k : ℕ) (hk : 1 ≤ k)
    (ht : p*t ≤ 4*k*(p+t)) (hg : 2*p ≤ t^2+t+6) : p ≤ 32*k^2+4*k+3 := by
  by_cases hp : p ≤ 8*k
  · have hh := Nat.mul_le_mul_right k hk
    nlinarith
  · have hp' : 8*k < p := by omega
    have hu : t ≤ 8*k := by
      by_contra! h
      have hbad := Nat.mul_lt_mul_of_pos_left h (show 0 < p by omega)
      have hd' := Nat.mul_lt_mul_of_pos_right hp' (show 0 < t by omega)
      nlinarith only [hbad,hd',ht]
    have hu2 := Nat.pow_le_pow_left hu 2
    nlinarith only [hu, hu2, hg]

theorem pow_dominates (k : ℕ) (hk : 80 ≤ k) :
    3*39^4*k^8 < 2^k := by
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, k = 80+j := ⟨k-80, by omega⟩
  induction j with
  | zero => decide
  | succ j ih =>
    have eq : (80+(j+1))^8+(j^8 + 632*j^7 + 174692*j^6 + 27583304*j^5 + 2721129530*j^4 + 171741673544*j^3 + 6772036978532*j^2 + 152529980360312*j + 1502423011148159) = 2*(80+j)^8 := by ring
    have hn : (80+(j+1))^8 ≤ 2*(80+j)^8 := by
      rw [← eq]
      exact Nat.le_add_right _ _
    have h1 := Nat.mul_le_mul_left (3*39^4) hn
    have h2 := Nat.mul_lt_mul_of_pos_right (ih (by omega)) (show 0 < 2 by decide)
    calc
      3*39^4*(80+j.succ)^8 ≤ (3*39^4*(80+j)^8)*2 := by
        simpa [Nat.succ_eq_add_one, Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h1
      _ < 2^(80+j)*2 := h2
      _ = 2^(80+j.succ) := by rw [Nat.succ_eq_add_one, ← Nat.add_assoc, pow_succ]

theorem finite_box (p t k : ℕ) (hp : 5 ≤ p) (hk : 4 ≤ k)
    (ht : p*t ≤ 4*k*(p+t)) (hg : 2*p ≤ t^2+t+6)
    (hv : 2^k ∣ 2*p^4+22*p+12) : k ≤ 79 ∧ p ≤ 200031 := by
  have hpup := project_p_upper p t k (by omega) ht hg
  have hpoly : 2*p^4+22*p+12 ≤ 3*p^4 := by
    obtain ⟨e,he⟩ : ∃ e : ℕ, p = 5+e := ⟨p-5, by omega⟩
    subst p
    have eq : (5+e)^4 = (22*(5+e)+12)+(503+478*e+150*e^2+20*e^3+e^4) := by ring
    rw [show 3*(5+e)^4 = 2*(5+e)^4+(5+e)^4 by ring, eq]
    omega
  have hkm : k ≤ 79 := by
    by_contra! h
    have hd := pow_dominates k (by omega)
    have h2k := Nat.le_of_dvd (show 0 < 2*p^4+22*p+12 by positivity) hv
    have ht2 : p ≤ 39*k^2 := by
      have hh := Nat.mul_le_mul_right k (show 1 ≤ k by omega)
      nlinarith
    have ht4 := Nat.pow_le_pow_left ht2 4
    have ht5 := Nat.mul_le_mul_left 3 ht4
    have ht6 : 3*(39*k^2)^4 = 3*39^4*k^8 := by ring
    rw [ht6] at ht5
    omega
  exact ⟨hkm, le_trans hpup (by
    have ht1 := Nat.pow_le_pow_left hkm 2
    nlinarith only [hkm, ht1])⟩

theorem no_nineteen (q : ℤ)
    (hφ : 32 ∣ 342*q-354) (hσ : 16 ∣ 381*q+369) : False := by
  obtain ⟨a,ha⟩ := hφ
  obtain ⟨b,hb⟩ := hσ
  omega


private def cutV : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1,n => if n%2=0 then 1+cutV fuel (n/2) else 0

theorem le_cutV {fuel k n : ℕ} (h : k ≤ fuel) (hd : 2^k ∣ n) : k ≤ cutV fuel n := by
  induction fuel generalizing k n with
  | zero => omega
  | succ f ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      obtain ⟨z,hz⟩ := hd
      have hh : n = 2*(2^k*z) := by rw [hz,pow_succ]; ring
      have hmod : n%2=0 := by omega
      have hdiv : n/2=2^k*z := by omega
      simp only [cutV, hmod, if_true]
      have hproof := ih (k:=k) (n:=n/2) (by omega) ⟨z,hdiv⟩
      omega

private def partCap (p K : ℕ) : ℕ :=
  if p ≤ 4*K then p^2 else min (p^2) (4*K*p/(p-4*K))

private def candidate (p K t : ℕ) : Bool :=
  let r := p+t
  (t ≥ 4) && (t%2==0) && (r%5!=0) &&
  ((p^2+6-3*p)%r==0) &&
  (2*p ≤ t^2+t+6) && (p*t ≤ 4*K*r) &&
  (7*p^3*t^2 ≤ 8*K*(p^2+1)*r^2)

private def rejects (p : ℕ) : Bool :=
  if p < 5 || p%2==0 then true else
    let K := cutV 79 (2*p^4+22*p+12)
    if K < 4 || p > 32*K^2+4*K+3 then true else
      (List.range (partCap p K + 1)).all fun t => !candidate p K t || (p==19 && t==12)

theorem reduceToRejects (p k t : ℕ) (hp : 5 ≤ p) (hpo : p%2=1)
    (hk : 4 ≤ k) (hK : k ≤ 79) (hfour : 4 ≤ t) (hte : t%2=0)
    (h5 : (p+t)%5 ≠ 0) (hdiv : p+t ∣ p^2+6-3*p)
    (htcap : t ≤ p^2) (hg : 2*p ≤ t^2+t+6)
    (hl : p*t ≤ 4*k*(p+t)) (hs : 7*p^3*t^2 ≤ 8*k*(p^2+1)*(p+t)^2)
    (hv : 2^k ∣ 2*p^4+22*p+12) (hc : rejects p = true) :
    p=19 ∧ t=12 := by
  let K := cutV 79 (2*p^4+22*p+12)
  have hkK : k ≤ K := le_cutV hK hv
  have hg4 : ¬K< 4 := by omega
  have hb : ¬p > 32*K^2+4*K+3 := by
    have hpB := project_p_upper p t k (by omega) hl hg
    have hmk := Nat.pow_le_pow_left hkK 2
    nlinarith only [hpB,hkK,hmk]
  have cap : t ≤ partCap p K := by
    unfold partCap
    split
    · exact htcap
    · rename_i h
      refine le_min htcap ?_
      apply (Nat.le_div_iff_mul_le (by omega)).2
      have hh : p*t ≤ 4*K*(p+t) := le_trans hl (by gcongr)
      have hh2 : (p-4*K)+4*K=p := Nat.sub_add_cancel (by omega)
      have hh3 := Nat.mul_le_mul_right t (le_of_eq hh2)
      nlinarith only [hh,hh3]

  have hw : candidate p K t = true := by
    have H1 : p*t ≤ 4*K*(p+t) := le_trans hl (by gcongr)
    have H2 : 7*p^3*t^2 ≤ 8*K*(p^2+1)*(p+t)^2 := le_trans hs (by gcongr)
    simp [candidate,hfour,hte,h5,Nat.mod_eq_zero_of_dvd hdiv,hg,H1,H2]
  have hpx : ¬p< 5 := by omega
  unfold rejects at hc
  change (if p < 5 || p%2==0 then true else
      if K < 4 || p > 32*K^2+4*K+3 then true else
        (List.range (partCap p K + 1)).all fun t => !candidate p K t || (p==19 && t==12)) = true at hc
  simp [hpx,hpo,hg4,hb] at hc
  rcases hc t cap with h | h
  · simp [hw] at h
  · exact h


theorem no_smaller_odd_root (e a p : ℕ) (hpa : p < a) (ha : a < 2^e)
    (hpodd : p%2=1) (haodd : a%2=1)
    (hda : 2^e ∣ a^4+11*a+6) (hdp : 2^e ∣ p^4+11*p+6) : False := by
  let c := a^3+a^2*p+a*p^2+p^3+11
  have ha1 : a ≡ 1 [MOD 2] := haodd
  have hp1 : p ≡ 1 [MOD 2] := hpodd
  have hc : c ≡ 15 [MOD 2] :=
    (((ha1.pow 3).add ((ha1.pow 2).mul hp1)).add (ha1.mul (hp1.pow 2))).add (hp1.pow 3)
      |>.add (Nat.ModEq.refl 11)
  have hc2 : ¬2 ∣ c := by
    intro hd
    have hz := Nat.mod_eq_zero_of_dvd hd
    change c%2=15%2 at hc
    omega
  have hco := Nat.Coprime.pow_left e (Nat.prime_two.coprime_iff_not_dvd.mpr hc2)
  have he : a^4+11*a+6 = (p^4+11*p+6)+(a-p)*c := by
    obtain ⟨d,hd⟩ : ∃ d : ℕ, a=p+d := ⟨a-p, by omega⟩
    subst a
    simp [c]
    ring
  have ht := Nat.dvd_sub hda hdp
  rw [he, Nat.add_sub_cancel_left] at ht
  have hh := Nat.le_of_dvd (show 0 < a-p by omega) (hco.dvd_of_dvd_mul_right ht)
  omega

theorem k_le_fourteen (p t k : ℕ) (hp : 5 ≤ p) (hpo : p%2=1) (hk : 4 ≤ k)
    (ht : p*t ≤ 4*k*(p+t)) (hg : 2*p ≤ t^2+t+6)
    (hv : 2^k ∣ 2*p^4+22*p+12) : k ≤ 14 := by
  have hpu := (finite_box p t k hp hk ht hg hv).2
  have hpB := project_p_upper p t k (by omega) ht hg
  have hV (e : ℕ) (he : e+1 ≤ k) : 2^e ∣ p^4+11*p+6 := by
    have hh := dvd_trans (pow_dvd_pow (2:ℕ) he) hv
    rw [pow_succ, Nat.mul_comm (2^e) 2,
      show 2*p^4+22*p+12 = 2*(p^4+11*p+6) by ring] at hh
    exact Nat.dvd_of_mul_dvd_mul_left (by decide) hh
  by_contra! h
  by_cases h16 : k ≤ 16
  · have hh := Nat.pow_le_pow_left h16 2
    exact no_smaller_odd_root 14 10299 p (by nlinarith only [hpB,h16,hh])
      (by decide) hpo (by decide) (by decide) (hV 14 (by omega))
  · by_cases h21 : k ≤ 21
    · have hh := Nat.pow_le_pow_left h21 2
      exact no_smaller_odd_root 16 43067 p (by nlinarith only [hpB,h21,hh])
        (by decide) hpo (by decide) (by decide) (hV 16 (by omega))
    · exact no_smaller_odd_root 21 1091643 p (by omega)
        (by decide) hpo (by decide) (by decide) (hV 21 (by omega))

private def blockGood (b : ℕ) : Bool :=
  (List.range 128).all fun i => rejects (8*(128*b+i)+3)

theorem rejects_of_residue (p : ℕ) (hp : p ≤ 6331) (hmod : p%8=3)
    (cert : (List.range 7).all blockGood = true) :
    rejects p = true := by
  let j := p/8
  let b := j/128
  let i := j%128
  have hpEq : p = 8*(128*b+i)+3 := by dsimp [b,i,j]; omega
  have hb : b < 7 := by dsimp [b,j]; omega
  have hi : i < 128 := by dsimp [i]; omega
  have hc := List.all_eq_true.mp cert b (List.mem_range.mpr hb)
  have hc' := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  simpa only [← hpEq] using hc'


theorem mod_eight_of_dvd {p : ℕ} (hpo : p%2=1)
    (hdiv : 16 ∣ 2*p^4+22*p+12) : p%8=3 := by
  let a := p%16
  have ha : a < 16 := Nat.mod_lt p (by decide)
  have he : a ≡ p [MOD 16] := Nat.mod_modEq _ _
  have he' : 2*a^4+22*a+12 ≡ 2*p^4+22*p+12 [MOD 16] :=
    (((Nat.ModEq.refl 2).mul (he.pow 4)).add ((Nat.ModEq.refl 22).mul he)).add (Nat.ModEq.refl 12)
  have hz : (2*a^4+22*a+12)%16 = 0 := Eq.trans he' (Nat.mod_eq_zero_of_dvd hdiv)
  have ho : a%2=1 := by dsimp [a]; omega
  have hh : a=3 ∨ a=11 := by
    interval_cases a
    all_goals first | decide | omega | norm_num at hz
  dsimp [a] at hh
  omega

theorem single_square_reverse_close (p r k : ℕ) (q : ℤ) (d s X : ℚ)
    (hp : 5 ≤ p) (hpo : p%2=1) (hr : p+4 ≤ r)
    (hro : (r-p)%2=0) (h5 : r%5 ≠ 0) (hk : 4 ≤ k)
    (hdiv : r ∣ p^2+6-3*p) (hg : 2*p ≤ (r-p)^2+(r-p)+6)
    (hd : ((r:ℚ)-p)/(p*r) ≤ d) (hds : d^2 ≤ k*s)
    (hs : s*(1-X) ≤ X-1/(r:ℚ)^3)
    (hX : (p:ℚ)^3*X ≤ 1+1/(p:ℚ)^2)
    (hv : 2^k ∣ 2*p^4+22*p+12)
    (hφ : (32:ℤ) ∣ (p:ℤ)*((p:ℤ)-1)*(q-1)-12)
    (hσ : (16:ℤ) ∣ ((p:ℤ)^2+p+1)*(q+1)-12)
    (cert : (List.range 7).all blockGood = true) :
    False := by
  let t := r-p
  have hrt : r = p+t := by dsimp [t]; omega
  have htp : (t:ℚ) = (r:ℚ)-p := Nat.cast_sub (by omega)
  obtain ⟨hl,hh⟩ := cauchy_filters (p:ℚ) r k d s X (by exact_mod_cast hp)
    (by exact_mod_cast hr) (by positivity) hd hds hs hX
  rw [← htp] at hl hh
  have hlin : p*t ≤ 4*k*(p+t) := by
    have H : p*t ≤ 4*k*r := by exact_mod_cast hl
    simpa only [← hrt] using H
  have hsq : 7*p^3*t^2 ≤ 8*k*(p^2+1)*(p+t)^2 := by
    have H : 7*p^3*t^2 ≤ 8*k*(p^2+1)*r^2 := by exact_mod_cast hh
    simpa only [← hrt] using H
  have h14 := k_le_fourteen p t k hp hpo hk hlin hg hv
  have hku : k ≤ 79 := by omega
  have hpu : p ≤ 6331 := by
    have hb := project_p_upper p t k (by omega) hlin hg
    have hsq := Nat.pow_le_pow_left h14 2
    nlinarith only [hb,h14,hsq]
  have hmod := mod_eight_of_dvd hpo (dvd_trans (show 16 ∣ 2^k by
    rw [show 16=2^4 by decide]
    exact pow_dvd_pow _ hk) hv)
  have htcap : t ≤ p^2 := by
    have h1 := Nat.mul_le_mul_right p hp
    have hQ : 0 < p^2+6-3*p := by
      rw [pow_two]
      omega
    have h2 := Nat.le_of_dvd hQ hdiv
    omega
  have ⟨he,_⟩ := reduceToRejects p k t hp hpo hk hku (by dsimp [t]; omega) hro
    (by simpa only [← hrt] using h5) (by simpa only [← hrt] using hdiv)
    htcap hg hlin hsq hv (rejects_of_residue p hpu hmod cert)
  subst p
  apply no_nineteen q
  · convert hφ using 1 <;> norm_num <;> ring
  · convert hσ using 1 <;> norm_num <;> ring

end ReverseBounds
end

section

namespace ReverseBounds

private def linMass (xs : List ℚ) : ℚ := xs.sum
private def sqMass (xs : List ℚ) : ℚ := (xs.map (·^2)).sum
private def pLin (xs : List ℚ) : ℚ := (xs.map (1-·)).prod
private def pSq (xs : List ℚ) : ℚ := (xs.map (fun x => 1-x^2)).prod

theorem sqGap (xs : List ℚ) (x : ℚ) :
    0 ≤ sqMass xs + (xs.length:ℚ)*x^2-2*x*linMass xs := by
  induction xs with
  | nil => simp [sqMass,linMass]
  | cons a xs ih =>
    simp only [sqMass,linMass,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ] at *
    nlinarith only [ih,sq_nonneg (a-x)]

theorem cauchyList (xs : List ℚ) :
    linMass xs ^ 2 ≤ (xs.length:ℚ)*sqMass xs := by
  induction xs with
  | nil => simp [sqMass,linMass]
  | cons a xs ih =>
    have hh := sqGap xs a
    simp only [sqMass,linMass,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ] at *
    nlinarith only [ih,hh]

theorem linProductBound (xs : List ℚ) (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    0 ≤ pLin xs ∧ pLin xs ≤ 1 ∧ 1-pLin xs ≤ linMass xs := by
  induction xs with
  | nil => norm_num [pLin,linMass]
  | cons x xs ih =>
    have hx0 := hx x (by simp)
    obtain ⟨hl,hu,hd⟩ := ih (fun a ha => hx a (by simp [ha]))
    change 0 ≤ (1-x)*pLin xs ∧ (1-x)*pLin xs ≤ 1 ∧
      1-(1-x)*pLin xs ≤ x+linMass xs
    refine ⟨mul_nonneg (by linarith [hx0.2]) hl, ?_, ?_⟩
    · have h := mul_le_mul_of_nonneg_right (show 1-x ≤ 1 by linarith [hx0.1]) hl
      linarith only [h,hu]
    · have h := mul_nonneg hx0.1 (show 0 ≤ 1-pLin xs by linarith)
      nlinarith only [h,hd]

theorem sqProductBound (xs : List ℚ) (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    0 ≤ sqMass xs ∧ 0 ≤ pSq xs ∧ (1+sqMass xs)*pSq xs ≤ 1 := by
  induction xs with
  | nil => norm_num [sqMass,pSq]
  | cons x xs ih =>
    have hx0 := hx x (by simp)
    obtain ⟨hs,hp,hB⟩ := ih (fun a ha => hx a (by simp [ha]))
    have h1 : x^2 ≤ 1 := by nlinarith only [hx0.2,mul_nonneg hx0.1 (show 0 ≤ 1-x by linarith)]
    change 0 ≤ x^2+sqMass xs ∧ 0 ≤ (1-x^2)*pSq xs ∧
      (1+(x^2+sqMass xs))*((1-x^2)*pSq xs) ≤ 1
    refine ⟨add_nonneg (sq_nonneg x) hs, mul_nonneg (by linarith) hp, ?_⟩
    have H : (1+(x^2+sqMass xs))*(1-x^2) ≤ 1+sqMass xs := by
      nlinarith only [mul_nonneg (sq_nonneg x) hs,sq_nonneg (x^2)]
    have hh := mul_le_mul_of_nonneg_right H hp
    nlinarith only [hh,hB]

theorem momentsFromList (p r : ℚ) (xs : List ℚ)
    (hp : 0 < p) (hr : 1 < r)
    (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1)
    (hd : 1/p ≤ 1-(1-1/r)*pLin xs)
    (hX : 0 ≤ 1-1/r^3) :
    (r-p)/(p*r) ≤ 1-pLin xs ∧
    (1-pLin xs)^2 ≤ (xs.length:ℚ)*sqMass xs ∧
    sqMass xs*(1-(1-(1-1/r^3)*pSq xs)) ≤
      (1-(1-1/r^3)*pSq xs)-1/r^3 := by
  obtain ⟨h0,h1,h2⟩ := linProductBound xs hx
  obtain ⟨hs,hprod,hB⟩ := sqProductBound xs hx
  have hr0 : 0 < r := by linarith
  have hg1 : (1:ℚ)/r ≤ 1 := (div_le_iff₀ hr0).2 (by linarith)
  have hg0 : 0 ≤ (1:ℚ)/r := by positivity
  have hd0 : 0 ≤ 1-pLin xs := by linarith
  have hdiv : (r-p)/(p*r) = 1/p-1/r := by field_simp
  have hs2 : (1-pLin xs)^2 ≤ linMass xs ^ 2 := by gcongr
  refine ⟨?_, le_trans hs2 (cauchyList xs), ?_⟩
  · rw [hdiv]
    have ha := mul_nonneg hg0 hd0
    nlinarith only [hd,ha]
  · have hh := mul_le_mul_of_nonneg_right hB hX
    nlinarith only [hh]

end ReverseBounds
end

section

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ReverseBounds.cert : (List.range 7).all ReverseBounds.blockGood = true := by
  decide +kernel

end

section

namespace ReverseBounds

theorem residual_products (xs : List ℚ) :
    ReverseNear.deficit ((xs.map fun x => (x,x^2)).map Prod.fst) = 1-pLin xs ∧
    ReverseNear.defect (xs.map fun x => (x,x^2)) = 1-pSq xs := by
  induction xs with
  | nil => simp [ReverseNear.deficit,ReverseNear.defect,pLin,pSq]
  | cons x xs ih =>
    change x+(1-x)*ReverseNear.deficit ((xs.map fun x => (x,x^2)).map Prod.fst) =
      1-(1-x)*pLin xs ∧
      x^2+(1-x^2)*ReverseNear.defect (xs.map fun x => (x,x^2)) = 1-(1-x^2)*pSq xs
    rw [ih.1, ih.2]
    constructor <;> ring

theorem reverse_error_identity (p q m : ℚ) (hp : 0 < p) (hm : 0 < m)
    (hgap : p^2*q=m+12) :
    p^3*(1-(p*(p-1)*(q-1)-12)*((p^2+p+1)*(q+1)-12)/m^2) =
      1+((24+12*p)*m+(p^7+23*p^4+12*p^3+144*p+144))/m^2 := by
  have hq : q=(m+12)/p^2 := (eq_div_iff (show p^2 ≠ 0 by positivity)).2 (by linarith only [hgap, show q*p^2=p^2*q by ring])
  rw [hq]
  field_simp
  ring

theorem divisor_combination (p : ℕ) (q : ℤ) (k : ℕ)
    (hφ : (2:ℤ)^k ∣ (p:ℤ)*((p:ℤ)-1)*(q-1)-12)
    (hσ : (2:ℤ)^k ∣ ((p:ℤ)^2+p+1)*(q+1)-12) :
    2^k ∣ 2*p^4+22*p+12 := by
  have h1 := dvd_mul_of_dvd_right hφ ((p:ℤ)^2+p+1)
  have h2 := dvd_mul_of_dvd_right hσ ((p:ℤ)*((p:ℤ)-1))
  have hsub := dvd_sub h2 h1
  have hidentity :
      (p:ℤ)*((p:ℤ)-1)*(((p:ℤ)^2+p+1)*(q+1)-12)
        - ((p:ℤ)^2+p+1)*((p:ℤ)*((p:ℤ)-1)*(q-1)-12) = 2*(p:ℤ)^4+22*(p:ℤ)+12 := by ring
  rw [hidentity] at hsub
  exact_mod_cast hsub


theorem no_reverse_long_one_square_products
    (p r q : ℕ) (m : ℚ) (xs : List ℚ)
    (hp : 5 ≤ p) (hpo : p%2=1) (hr : p+2 ≤ r) (hro : r%2=1)
    (hrp : r.Prime) (hq : 0 < q) (hk : 4 ≤ xs.length)
    (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1)
    (hm : ((p:ℚ)+2)^6 ≤ m)
    (hgap : (p:ℚ)^2*q=m+12)
    (hrC : r ∣ (p+2)*(p^2+6-3*p))
    (hLin : (1-1/(r:ℚ))*pLin xs = ((p:ℚ)*(p-1)*((q:ℚ)-1)-12)/m)
    (hSq : (1-1/(r:ℚ)^3)*pSq xs =
      (((p:ℚ)*((p:ℚ)-1)*((q:ℚ)-1)-12)*(((p:ℚ)^2+p+1)*((q:ℚ)+1)-12))/m^2)
    (hφ : (2:ℤ)^(xs.length+1) ∣ (p:ℤ)*((p:ℤ)-1)*((q:ℤ)-1)-12)
    (hσ : (2:ℤ)^xs.length ∣ ((p:ℤ)^2+p+1)*((q:ℤ)+1)-12) :
    False := by
  let P : ℚ := p
  let R : ℚ := r
  let Q : ℚ := q
  let C := P^2*(P-1)+12
  let F := P*(P-1)*(Q-1)-12
  let S := (P^2+P+1)*(Q+1)-12
  let X := 1-(1-1/R^3)*pSq xs
  have hp5 : 5 ≤ P := by dsimp [P]; exact_mod_cast hp
  have hp0 : 0 < P := by linarith
  have hq0 : 0 < Q := by dsimp [Q]; exact_mod_cast hq
  have hr1 : 1 < R := by dsimp [R]; exact_mod_cast (show 1 < r by omega)
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hFx : pLin xs*(1-1/R) = F/m := by
    change (1-1/R)*pLin xs = F/m at hLin
    simpa only [mul_comm] using hLin
  have hXform : X = 1-F*S/m^2 := by dsimp [X]; rw [hSq]
  have hCe : P*(m-F)-m=C := by
    have H : m=P^2*Q-12 := by change P^2*Q=m+12 at hgap; linarith
    rw [H]
    dsimp [F,C]
    ring
  have hD : 1-(1-1/R)*pLin xs = 1/P+C/(P*m) := by
    rw [mul_comm (1-1/R) (pLin xs),hFx]
    field_simp
    linarith only [hCe]
  have hC0 : 0 ≤ C := add_nonneg (mul_nonneg (sq_nonneg P) (by linarith)) (by norm_num)
  have hv := divisor_combination p (q:ℤ) xs.length
    (dvd_trans (pow_dvd_pow (2:ℤ) (by omega : xs.length ≤ xs.length+1)) hφ) hσ
  by_cases hn : r=p+2
  · have hR : R=P+2 := by dsimp [R,P]; exact_mod_cast hn
    have hCcap : C ≤ (P+2)^3 := by
      dsimp [C]
      have h := mul_nonneg (show 0 ≤ P-5 by linarith) (show 0 ≤ 7*P+47 by positivity)
      nlinarith only [h]
    have hN := ReverseNear.original_reverse_defect P Q (P^2*Q) m (F+12) (S+12) F S
      hp5 hq0 hm0 rfl (by dsimp [F]; ring) (by dsimp [S]; ring) hgap rfl rfl
    have hX0 : 1/P^3 < X := by rwa [hXform]
    let pairs := xs.map fun x => (x,x^2)
    apply ReverseNear.no_nearest_square P m C pairs hp5 hm hCcap
    · intro a ha
      obtain ⟨x,hxmem,rfl⟩ := List.mem_map.mp ha
      exact ⟨(hx x hxmem).1,(hx x hxmem).2,sq_nonneg x,le_refl _⟩
    · change 1/(P+2)+(1-1/(P+2))*ReverseNear.deficit (pairs.map Prod.fst) = _
      rw [(residual_products xs).1, ← hR]
      linarith only [hD, show 1/R+(1-1/R)*(1-pLin xs)=1-(1-1/R)*pLin xs by ring]
    · change 1/P^3 < 1/(P+2)^3+(1-1/(P+2)^3)*ReverseNear.defect pairs
      rw [(residual_products xs).2, ← hR]
      have he : 1/R^3+(1-1/R^3)*(1-pSq xs)=X := by dsimp [X]; ring
      rwa [he]
  · have hrQ : r ∣ p^2+6-3*p := by
      rcases hrp.dvd_mul.mp hrC with hh|hh
      · have hb := Nat.le_of_dvd (show 0 < p+2 by omega) hh
        omega
      · exact hh
    have hr4 : p+4 ≤ r := by omega
    have hte : (r-p)%2=0 := by omega
    have hr5 : r%5 ≠ 0 := by
      intro he
      have hh := Nat.dvd_of_mod_eq_zero he
      have pp := (Nat.dvd_prime hrp).mp hh
      omega
    have hsub : 3*p ≤ p^2+6 := by
      have h := Nat.mul_le_mul_right p hp
      nlinarith
    have hqI : (r:ℤ) ∣ (p:ℤ)^2-3*p+6 := by
      have hc : ((p^2+6-3*p:ℕ):ℤ)=(p:ℤ)^2-3*p+6 := by
        rw [Int.ofNat_sub hsub]
        push_cast
        ring
      rw [← hc]
      exact_mod_cast hrQ
    have ho : Odd (r:ℤ) := ⟨(r/2:ℕ), by exact_mod_cast (show r=2*(r/2)+1 by omega)⟩
    have hteI : Even ((r:ℤ)-(p:ℤ)) := ⟨((r-p)/2:ℕ), by
      have H : r=p+(r-p)/2+(r-p)/2 := by omega
      have H' : (r:ℤ)=p+(((r-p)/2:ℕ):ℤ)+(((r-p)/2:ℕ):ℤ) := by exact_mod_cast H
      omega⟩
    have hgZ := ReverseNear.square_prime_gap (p:ℤ) (r:ℤ) (by exact_mod_cast hp)
      (by exact_mod_cast (show p≤ r by omega)) ho hteI hqI
    rw [← Int.ofNat_sub (show p≤ r by omega)] at hgZ
    have hg : 2*p ≤ (r-p)^2+(r-p)+6 := by exact_mod_cast hgZ
    have hD0 : 1/P ≤ 1-(1-1/R)*pLin xs := by rw [hD]; linarith [div_nonneg hC0 (show 0≤ P*m by positivity)]
    obtain ⟨hda,hds,hsa⟩ := momentsFromList P R xs hp0 hr1 hx hD0 (by
      have H : (1:ℚ)≤ R^3 := by nlinarith [pow_nonneg (show 0≤ R-1 by linarith) 3]
      exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).2 (by simpa using H)))
    have hXe : P^3*X ≤ 1+1/P^2 := by
      rw [hXform,reverse_error_identity P Q m hp0 hm0 hgap]
      exact error_bound P m hp5 hm
    have hφ32 := dvd_trans (show (32:ℤ) ∣ (2:ℤ)^(xs.length+1) by
      rw [show (32:ℤ)=2^5 by decide]; exact pow_dvd_pow _ (by omega)) hφ
    have hσ16 := dvd_trans (show (16:ℤ) ∣ (2:ℤ)^xs.length by
      rw [show (16:ℤ)=2^4 by decide]; exact pow_dvd_pow _ hk) hσ
    exact single_square_reverse_close p r xs.length q (1-pLin xs) (sqMass xs) X hp hpo hr4 hte hr5 hk
      hrQ hg hda hds hsa hXe hv hφ32 hσ16 cert

end ReverseBounds
end

section

namespace ReverseBounds

open scoped ArithmeticFunction

private def phiTail (is : List ℕ) := (is.map fun z => z-1).prod
private def sigTail (is : List ℕ) := (is.map fun z => z+1).prod
private def recipTail (is : List ℕ) := is.map fun z : ℕ => 1/(z:ℚ)

theorem tail_product_lower (b : ℕ) (is : List ℕ) (h : ∀ z ∈ is, b ≤ z) :
    b^is.length ≤ is.prod := by
  induction is with
  | nil => simp
  | cons x is ih =>
    have hh := Nat.mul_le_mul (h x (by simp)) (ih (fun z hz => h z (by simp [hz])))
    simpa [pow_succ, Nat.mul_comm] using hh

theorem tail_two_divisibility (is : List ℕ) (h : ∀ z ∈ is, z%2=1) :
    2^is.length ∣ phiTail is ∧ 2^is.length ∣ sigTail is := by
  induction is with
  | nil => simp [phiTail,sigTail]
  | cons x is ih =>
    have ho := h x (by simp)
    obtain ⟨hl,hu⟩ := ih (fun z hz => h z (by simp [hz]))
    have h1 : 2 ∣ x-1 := ⟨x/2, by omega⟩
    have h2 : 2 ∣ x+1 := ⟨x/2+1, by omega⟩
    change 2^(is.length+1) ∣ (x-1)*phiTail is ∧ 2^(is.length+1) ∣ (x+1)*sigTail is
    rw [pow_succ,Nat.mul_comm (2^is.length) 2]
    exact ⟨mul_dvd_mul h1 hl,mul_dvd_mul h2 hu⟩

theorem tail_euler_products (is : List ℕ) (h : ∀ z ∈ is, 1 ≤ z) :
    pLin (recipTail is) = (phiTail is:ℚ)/(is.prod:ℚ) ∧
    pSq (recipTail is) = ((phiTail is:ℚ)*(sigTail is:ℚ))/(is.prod:ℚ)^2 := by
  induction is with
  | nil => norm_num [pLin,pSq,phiTail,sigTail,recipTail]
  | cons x is ih =>
    have hx := h x (by simp)
    have hx0 : (0:ℚ)< x := by exact_mod_cast (show 0< x by omega)
    have hlo : ∀ z ∈ is, 1 ≤ z := fun z hz => h z (by simp [hz])
    have hn' := tail_product_lower 1 is hlo
    have hn : (0:ℚ) < is.prod := by exact_mod_cast (show 0 < is.prod by rw [one_pow] at hn'; omega)
    obtain ⟨hF,hS⟩ := ih hlo
    change (1-1/(x:ℚ))*pLin (recipTail is) =
      (((x-1)*phiTail is:ℕ):ℚ)/((x*is.prod:ℕ):ℚ) ∧
      (1-(1/(x:ℚ))^2)*pSq (recipTail is) =
        ((((x-1)*phiTail is:ℕ):ℚ)*(((x+1)*sigTail is:ℕ):ℚ))/(((x*is.prod:ℕ):ℚ)^2)
    rw [hF,hS]
    push_cast [Nat.cast_sub hx]
    constructor <;> (field_simp <;> ring)

theorem prime_notmem_coprime_list (p : ℕ) (is : List ℕ) (hp : p.Prime)
    (hi : ∀ z ∈ is, z.Prime) (hz : p ∉ is) : p.Coprime is.prod := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  induction is with
  | nil => exact hp.not_dvd_one hd
  | cons x is ih =>
    rcases hp.dvd_mul.mp hd with h|h
    · rcases (Nat.dvd_prime (hi x (by simp))).mp h with h|h
      · exact hp.ne_one h
      · exact hz (by simp [h])
    · exact ih (fun z hz => hi z (by simp [hz])) (fun hm => hz (by simp [hm])) h

theorem tail_arithmetic (is : List ℕ) (hn : is.Nodup) (hi : ∀ z ∈ is, z.Prime) :
    Nat.totient is.prod = phiTail is ∧ ArithmeticFunction.sigma 1 is.prod = sigTail is := by
  induction is with
  | nil => norm_num [phiTail,sigTail,ArithmeticFunction.sigma_one_apply]
  | cons x is ih =>
    obtain ⟨hnot,hn'⟩ := List.nodup_cons.mp hn
    have hx := hi x (by simp)
    have htail : ∀ z ∈ is, z.Prime := fun z hz => hi z (by simp [hz])
    have hc := prime_notmem_coprime_list x is hx htail hnot
    obtain ⟨hF,hS⟩ := ih hn' htail
    change Nat.totient (x*is.prod) = (x-1)*phiTail is ∧ ArithmeticFunction.sigma 1 (x*is.prod) = (x+1)*sigTail is
    rw [Nat.totient_mul hc,Nat.totient_prime hx,hF,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc,hS]
    have hPrime : ArithmeticFunction.sigma 1 x = x+1 := by
      simpa [add_comm,Finset.sum_range_succ] using ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) hx
    rw [hPrime]
    simp

theorem square_arithmetic (p w : ℕ) (hp : p.Prime) (hc : p.Coprime w) :
    Nat.totient (p^2*w) = p*(p-1)*Nat.totient w ∧ ArithmeticFunction.sigma 1 (p^2*w)=(p^2+p+1)*ArithmeticFunction.sigma 1 w := by
  have hc' := hc.pow_left 2
  rw [Nat.totient_mul hc', ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc']
  rw [show Nat.totient (p^2) = p*(p-1) by
    simpa using Nat.totient_prime_pow_succ hp 1]
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  constructor
  · rfl
  · have hh : (∑ j ∈ Finset.range (2+1), p^j) = p^2+p+1 := by
      rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
      simp only [Finset.range_zero,Finset.sum_empty,pow_zero,pow_one,zero_add]
      ring
    rw [hh]

theorem no_reverse_long_one_square
    (p r q : ℕ) (is : List ℕ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hr : r.Prime)
    (hp5 : 5 ≤ p) (hpo : p%2=1)
    (hrp : p+2 ≤ r) (hro : r%2=1)
    (hk : 4 ≤ is.length) (hnd : is.Nodup) (hrnot : r ∉ is)
    (htail : ∀ z ∈ is, z.Prime ∧ p+2 ≤ z ∧ z%2=1)
    (hgap : r^2*is.prod+12=p^2*q)
    (hφ : Nat.totient (r^2*is.prod)+12=Nat.totient (p^2*q))
    (hσ : ArithmeticFunction.sigma 1 (r^2*is.prod)+12=ArithmeticFunction.sigma 1 (p^2*q)) : False := by
  let U := is.prod
  let m := r^2*U
  have hr0 : 0 < r := hr.pos
  have hr1 : 1 ≤ r := hr.pos
  have hp1 : 1 ≤ p := hp.pos
  have hq1 : 1 ≤ q := hq.pos
  have hc : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
  have htr : ∀ z ∈ is, z.Prime := fun z hz => (htail z hz).1
  have hrc := prime_notmem_coprime_list r is hr htr hrnot
  obtain ⟨hF,hS⟩ := tail_arithmetic is hnd htr
  obtain ⟨hFM,hSM⟩ := square_arithmetic r U hr hrc
  obtain ⟨hFN,hSN⟩ := square_arithmetic p q hp hc
  change Nat.totient U = _ at hF
  change ArithmeticFunction.sigma 1 U = _ at hS
  have hSqPrime : ArithmeticFunction.sigma 1 q = q+1 := by
    simpa [add_comm,Finset.sum_range_succ] using ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) hq
  rw [hF] at hFM
  rw [hS] at hSM
  rw [Nat.totient_prime hq] at hFN
  rw [hSqPrime] at hSN
  change Nat.totient m+12 = _ at hφ
  change ArithmeticFunction.sigma 1 m+12 = _ at hσ
  rw [show Nat.totient m = r*(r-1)*phiTail is from hFM,hFN] at hφ
  rw [show ArithmeticFunction.sigma 1 m = (r^2+r+1)*sigTail is from hSM,hSN] at hσ
  have hΦZ : (r:ℤ)*((r:ℤ)-1)*phiTail is = (p:ℤ)*((p:ℤ)-1)*((q:ℤ)-1)-12 := by
    have H := congrArg (fun x : ℕ => (x:ℤ)) hφ
    push_cast [Int.ofNat_sub hr1, Int.ofNat_sub hp1, Int.ofNat_sub hq1] at H
    linarith only [H]
  have hSigZ : ((r:ℤ)^2+r+1)*sigTail is = ((p:ℤ)^2+p+1)*((q:ℤ)+1)-12 := by
    have H := congrArg (fun x : ℕ => (x:ℤ)) hσ
    push_cast at H
    linarith only [H]
  have hmZ : (m:ℤ) = (p:ℤ)^2*q-12 := by
    change m+12 = p^2*q at hgap
    have H : (m:ℤ)+12=(p:ℤ)^2*q := by exact_mod_cast hgap
    linarith only [H]
  have hCnat : r ∣ (p+2)*(p^2+6-3*p) := by
    let FM := (r:ℤ)*((r:ℤ)-1)*phiTail is
    have hrFm : (r:ℤ) ∣ FM := ⟨((r:ℤ)-1)*phiTail is, by dsimp [FM]; ring⟩
    have hrM : (r:ℤ) ∣ (m:ℤ) := ⟨(r:ℤ)*U,by dsimp [m]; push_cast; ring⟩
    have hRd := dvd_sub (dvd_mul_of_dvd_right (dvd_sub hrM hrFm) (p:ℤ)) hrM
    have he : (p:ℤ)*((m:ℤ)-FM)-m = ((p:ℤ)+2)*((p:ℤ)^2+6-3*p) := by
      have hh : FM = (p:ℤ)*((p:ℤ)-1)*((q:ℤ)-1)-12 := hΦZ
      rw [hmZ,hh]
      ring
    rw [he] at hRd
    have hs : 3*p ≤ p^2+6 := by nlinarith [Nat.mul_le_mul_right p hp5]
    have eq : (((p+2)*(p^2+6-3*p):ℕ):ℤ) = ((p:ℤ)+2)*((p:ℤ)^2+6-3*p) := by
      push_cast [Int.ofNat_sub hs]
      ring
    rw [← eq] at hRd
    exact_mod_cast hRd
  obtain ⟨hdF,hdS⟩ := tail_two_divisibility is (fun z hz => (htail z hz).2.2)
  have he2 : 2 ∣ r-1 := ⟨r/2, by omega⟩
  have hdΦ : 2^(is.length+1) ∣ r*(r-1)*phiTail is := by
    rw [pow_succ,Nat.mul_comm (2^is.length) 2]
    have h := mul_dvd_mul he2 hdF
    exact dvd_trans h ⟨r, by ring⟩
  have hdSig : 2^is.length ∣ (r^2+r+1)*sigTail is := dvd_mul_of_dvd_right hdS _
  have hdΦZ : (2:ℤ)^(is.length+1) ∣ (r:ℤ)*((r:ℤ)-1)*phiTail is := by
    have H : ((2^(is.length+1):ℕ):ℤ) ∣ ((r*(r-1)*phiTail is:ℕ):ℤ) := by exact_mod_cast hdΦ
    push_cast [Int.ofNat_sub hr1] at H
    exact H
  have hdSigZ : (2:ℤ)^is.length ∣ ((r:ℤ)^2+r+1)*sigTail is := by exact_mod_cast hdSig
  rw [hΦZ] at hdΦZ
  rw [hSigZ] at hdSigZ
  let xs := recipTail is
  have hlen : xs.length=is.length := by simp [xs,recipTail]
  have hposU : 0 < U := by
    have H := tail_product_lower 1 is (fun z hz => by have HH := (htail z hz).2.1; omega)
    rw [one_pow] at H
    change 0 < is.prod
    omega
  have hM : ((m:ℕ):ℚ) = (r:ℚ)^2*(U:ℚ) := by simp only [m,Nat.cast_mul,Nat.cast_pow]
  have hΦQ : (r:ℚ)*((r:ℚ)-1)*phiTail is = (p:ℚ)*((p:ℚ)-1)*((q:ℚ)-1)-12 := by exact_mod_cast hΦZ
  have hSigQ : ((r:ℚ)^2+r+1)*sigTail is = ((p:ℚ)^2+p+1)*((q:ℚ)+1)-12 := by exact_mod_cast hSigZ
  obtain ⟨hLin,hSq⟩ := tail_euler_products is (fun z hz => by have HH := (htail z hz).2.1; omega)
  change pLin xs = (phiTail is:ℚ)/(U:ℚ) at hLin
  change pSq xs = ((phiTail is:ℚ)*(sigTail is:ℚ))/(U:ℚ)^2 at hSq
  have hrQ : (0:ℚ)< r := by exact_mod_cast hr0
  have huQ : (0:ℚ)< U := by exact_mod_cast hposU
  refine no_reverse_long_one_square_products p r q m xs hp5 hpo hrp hro hr hq.pos (by rwa [hlen]) ?_ ?_ ?_ hCnat ?_ ?_ ?_ ?_
  · intro x hx
    simp only [xs,recipTail] at hx
    have hex : ∃ z : ℕ, z ∈ is ∧ 1/(z:ℚ)=x := List.mem_map.mp hx
    obtain ⟨z,hz,he⟩ := hex
    rw [← he]
    have hzero : (0:ℚ)< z := by exact_mod_cast (show 0< z from (htail z hz).1.pos)
    have hOne : (1:ℚ)≤ z := by exact_mod_cast (show 1≤ z from (htail z hz).1.pos)
    exact ⟨by positivity, (div_le_iff₀ hzero).2 (by simpa using hOne)⟩
  · exact_mod_cast (show (p+2)^6 ≤ m from by
      have hB := tail_product_lower (p+2) is (fun z hz => (htail z hz).2.1)
      have hP := Nat.pow_le_pow_right (show 0 < p+2 by omega) hk
      have hT := Nat.mul_le_mul (Nat.pow_le_pow_left hrp 2) (le_trans hP hB)
      simpa only [← pow_add] using hT)
  · change m+12 = p^2*q at hgap
    exact_mod_cast hgap.symm
  · rw [hLin,hM,← hΦQ]
    field_simp <;> ring
  · rw [hSq,hM,← hΦQ,← hSigQ]
    field_simp <;> ring
  · simpa only [hlen] using hdΦZ
  · simpa only [hlen] using hdSigZ

end ReverseBounds
end

section

namespace A056777
open ArithmeticFunction
open scoped BigOperators

theorem single_repetition_list {m r : ℕ} (hm : 0< m) (hr : r∈m.primeFactors)
    (h₂ : m.factorization r=2)
    (h₁ : ∀ t∈m.primeFactors, t≠r → m.factorization t=1)
    (hmany : 6≤ m.primeFactorsList.length) :
    ∃ l : List ℕ, m=r^2*l.prod ∧ l.Nodup ∧ r∉l ∧ 4≤ l.length ∧
        ∀ t∈l, t∈m.primeFactors := by
  let S := m.primeFactors.erase r
  let l := S.toList
  have he (t : ℕ) (ht : t∈S) : m.factorization t=1 :=
    h₁ t (Finset.mem_erase.mp ht).2 (Finset.mem_erase.mp ht).1
  have main := Nat.prod_factorization_pow_eq_self hm.ne'
  change (∏ t∈m.primeFactors,t^(m.factorization t))=m at main
  have hP : (∏ t∈S,t)=∏ t∈S,t^(m.factorization t) := by
    apply Finset.prod_congr rfl
    intro t ht
    rw [he t ht,pow_one]
  have hprod : m=r^2*l.prod := by
    dsimp [l]
    rw [Finset.prod_toList,hP]
    have J := Finset.mul_prod_erase m.primeFactors (fun t => t^(m.factorization t)) hr
    rw [h₂] at J
    exact main.symm.trans J.symm
  have hx : excessExp m=1 := by
    unfold excessExp
    have H := Finset.sum_erase_add m.primeFactors (fun t => m.factorization t-1) hr
    change (∑ t∈S, (m.factorization t-1))+(m.factorization r-1)=_ at H
    have H0 : (∑ t∈S, (m.factorization t-1))=0 := by
      apply Finset.sum_eq_zero
      intro t ht
      simp [he t ht]
    rw [H0,h₂] at H
    exact H.symm
  have h₃ := excess_exp_add_card (m:=m)
  have h₄ : l.length=m.primeFactors.card-1 := by
    dsimp [l,S]
    rw [Finset.length_toList,Finset.card_erase_of_mem hr]
  refine ⟨l,hprod,Finset.nodup_toList _,?_,by omega,?_⟩
  · simp [l,S]
  · intro t ht
    have hh : t∈S := Finset.mem_toList.mp ht
    exact (Finset.mem_erase.mp hh).2

theorem no_original_reverse_long_partner {p q m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp5 : 5≤ p) (hq5 : 5≤ q) (hpo : Odd p)
    (hm : 0< m) (hmo : Odd m) (hpq : (p^2).Coprime q) (hcop : (p^2*q).Coprime m)
    (hcard : 3≤ m.primeFactors.card) (hmany : 6≤ m.primeFactorsList.length)
    (hgap : m+12=p^2*q)
    (hφ : m.totient+12=(p^2*q).totient)
    (hσ : ArithmeticFunction.sigma 1 m+12=ArithmeticFunction.sigma 1 (p^2*q)) : False := by
  have GQ : (m:ℚ)=(p:ℚ)^2*q+(-12) := by
    have H : (m:ℚ)+12=(p:ℚ)^2*q := by exact_mod_cast hgap
    linarith
  have FQ : (m.totient:ℚ)=((p^2*q).totient:ℚ)+(-12) := by
    have H : (m.totient:ℚ)+12=((p^2*q).totient:ℚ) := by exact_mod_cast hφ
    linarith
  have SQ : ((ArithmeticFunction.sigma 1) m:ℚ)=((ArithmeticFunction.sigma 1) (p^2*q):ℚ)+(-12) := by
    have H : ((ArithmeticFunction.sigma 1) m:ℚ)+12=((ArithmeticFunction.sigma 1) (p^2*q):ℚ) := by exact_mod_cast hσ
    linarith
  have GI : (m:ℤ)=(p:ℤ)^2*q+(-12) := by
    have H : (m:ℤ)+12=(p:ℤ)^2*q := by exact_mod_cast hgap
    linarith
  have FI : (m.totient:ℤ)=((p^2*q).totient:ℤ)+(-12) := by
    have H : (m.totient:ℤ)+12=((p^2*q).totient:ℤ) := by exact_mod_cast hφ
    linarith
  have SI : ((ArithmeticFunction.sigma 1) m:ℤ)=((ArithmeticFunction.sigma 1) (p^2*q):ℤ)+(-12) := by
    have H : ((ArithmeticFunction.sigma 1) m:ℤ)+12=((ArithmeticFunction.sigma 1) (p^2*q):ℤ) := by exact_mod_cast hσ
    linarith
  obtain ⟨_,_,_,_,_,H⟩ := square_endpoint_both_modes_repetition_reduction hp hq hp5 hq5 hm hmo hpq hcop
    hcard hmany GI FI SI (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
  obtain ⟨hUpper,hUnique⟩ := H rfl
  by_cases hSquarefree : ∀ t∈m.primeFactors,m.factorization t=1
  · exact SquarefreePrefix.no_long_squarefree_partner hp hq hp5 hq5 hm hmo hpq hcop
      hmany hSquarefree GQ FQ SQ (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
  push_neg at hSquarefree
  obtain ⟨r,rr,re⟩ := hSquarefree
  have rr2 : m.factorization r=2 := by
    have H := hUpper r rr
    have V := (Nat.prime_of_mem_primeFactors rr).factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors rr)
    omega
  have hOne (t : ℕ) (tt : t∈m.primeFactors) (tn : t≠r) : m.factorization t=1 := by
    have hpos := (Nat.prime_of_mem_primeFactors tt).factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors tt)
    by_contra hb
    exact tn (hUnique t tt r rr (by omega) (by omega))
  obtain ⟨l,hl,lnd,rnot,lk,ls⟩ := single_repetition_list hm rr rr2 hOne hmany
  obtain ⟨_,hLarge,_⟩ := square_endpoint_both_modes_mixed_sector hp hq hp5 hq5 hm hmo hpq hcop
    hcard hmany GQ FQ SQ (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
  have pNe : p≠q := (Nat.coprime_primes hp hq).mp ((Nat.coprime_pow_left_iff (by decide : 0< 2) p q).mp hpq)
  have oddFactor (t : ℕ) (tt : t∈m.primeFactors) : t%2=1 := by
    obtain ⟨j,hj⟩ := hmo
    have hmod : m%2=1 := by omega
    by_contra hb
    have ev : 2∣t := Nat.dvd_of_mod_eq_zero (by omega)
    have H := Nat.mod_eq_zero_of_dvd (dvd_trans ev (Nat.dvd_of_mem_primeFactors tt))
    omega
  have hTail : ∀ z∈l,z.Prime ∧ p+2≤ z ∧ z%2=1 := by
    intro z hz
    exact ⟨Nat.prime_of_mem_primeFactors (ls z hz),hLarge z (ls z hz),oddFactor z (ls z hz)⟩
  have pOdd : p%2=1 := by obtain ⟨j,hj⟩ := hpo; omega
  rw [hl] at hgap hφ hσ
  exact ReverseBounds.no_reverse_long_one_square p r q l hp hq pNe
    (Nat.prime_of_mem_primeFactors rr) hp5 pOdd (hLarge r rr) (oddFactor r rr) lk lnd rnot
    hTail hgap hφ hσ

end A056777

end

section

namespace A056777.LowSupport
open scoped BigOperators

theorem no_geom_matching (p r : ℕ) (B k : ℤ)
    (hp : p.Prime) (hr : r.Prime) (hskip : r≠p+1)
    (hB : (r:ℤ)+1≤ B) (hshape : B=(r:ℤ)+1 ∨ (r:ℤ)^2≤ B)
    (hk : 1≤ k)
    (h : k*(((r:ℤ)-p-1)*B+1)=(r:ℤ)*B-p) : False := by
  let a : ℤ := p
  let b : ℤ := r
  let d : ℤ := b-a-1
  have ha : 2≤ a := by dsimp [a]; exact_mod_cast hp.two_le
  have hb : 2≤ b := by dsimp [b]; exact_mod_cast hr.two_le
  change b+1≤ B at hB
  change B=b+1 ∨ b^2≤ B at hshape
  change k*(d*B+1)=b*B-a at h
  have hD : 1≤ d := by
    by_contra hb'
    have hne : b≠a+1 := by
      intro hh
      apply hskip
      dsimp [a,b] at hh
      exact_mod_cast hh
    have hh : b≤ a := by dsimp [d] at hb'; omega
    have he : 0≤(a-b+1)*B-1 := by
      have hh' : 1≤ a-b+1 := by omega
      nlinarith [mul_nonneg (show 0≤ a-b by omega) (show 0≤ B by omega)]
    have hh2 := mul_le_mul_of_nonneg_right hk he
    have hPos := mul_pos (show 0< a+1 by omega) (show 0< B-1 by omega)
    dsimp [d] at h
    linarith only [h,hh2,hPos]
  have hA : (b-k*d)*B=a+k := by linarith only [h]
  have hKd : k*d< b := by
    by_contra hc
    have z := mul_nonpos_of_nonpos_of_nonneg (show b-k*d≤ 0 by omega) (show 0≤ B by omega)
    linarith only [hA,z,ha,hk]
  have hkB : k< b := by
    have hh := mul_le_mul_of_nonneg_right hD (show 0≤ k by omega)
    linarith only [hh,hKd]
  have hCoeff : 1≤ b-k*d := by omega
  have hLower := mul_le_mul_of_nonneg_right hCoeff (show 0≤ B by omega)
  have hSum : B≤ a+k := by linarith only [hLower,hA]
  have hab : a< b := by dsimp [d] at hD; omega
  rcases hshape with hEq|hSq
  · have hOne : b-k*d=1 := by
      by_contra hn
      have HH : 2≤ b-k*d := by omega
      have HH' := mul_le_mul_of_nonneg_right HH (show 0≤ B by omega)
      linarith only [hEq,HH',hA,hab,hkB]
    have hK : k=d+2 := by rw [hOne,hEq] at hA; dsimp [d]; omega
    have hSquare : b=(d+1)^2 := by rw [hK] at hOne; linarith only [hOne]
    have hdpos : 0≤ d+1 := by omega
    have hdNat : (2:ℕ)≤(d+1).toNat := by omega
    have hNat : r=((d+1).toNat)^2 := by
      have H : ((d+1).toNat:ℤ)=d+1 := Int.toNat_of_nonneg hdpos
      rw [←H] at hSquare
      dsimp [b] at hSquare
      exact_mod_cast hSquare
    let x := (d+1).toNat
    have hx : x< r := by change r=x^2 at hNat; change 2≤ x at hdNat; nlinarith
    have hdvd : x∣r := by rw [hNat]; exact dvd_pow_self x (by decide)
    exact (Nat.prime_def_lt'.mp hr).2 x hdNat hx hdvd
  · have hQ : 2*b≤ b^2 := by nlinarith
    linarith only [hQ,hSq,hSum,hab,hkB]

theorem no_two_base_one_singleton (p q r s e : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hP : (p^2).Coprime q) (hR : (r^(e+1)).Coprime s)
    (hpr : p≠r) (hskip : r≠p+1) (he : 2≤ e)
    (hf : (p^2*q).totient+r^(e+1)*s=(r^(e+1)*s).totient+p^2*q)
    (hg : ArithmeticFunction.sigma 1 (p^2*q)+r^(e+1)*s=
      ArithmeticFunction.sigma 1 (r^(e+1)*s)+p^2*q) : False := by
  let P : ℤ := p
  let Q : ℤ := q
  let R : ℤ := r
  let S : ℤ := s
  let B : ℤ := ∑ i∈Finset.range e, R^i
  let A : ℤ := ∑ i∈Finset.range (e+1), R^i
  have hBmul : R^e=(R-1)*B+1 := by
    have H := geom_sum_mul_add (R-1) e
    rw [sub_add_cancel] at H
    simpa [B,mul_comm] using H.symm
  have hA : A=R*B+1 := by
    dsimp [A]
    rw [Finset.sum_range_succ]
    change B+R^e=_
    rw [hBmul]; ring
  have hR0 : 0≤ R := by dsimp [R]; positivity
  have hBtwo : R+1≤ B := by
    have H := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono he)
      (fun i _ _ => pow_nonneg hR0 i : ∀ i∈Finset.range e, i∉Finset.range 2 → 0≤ R^i)
    rw [geom_sum_two] at H
    exact H
  have hShape : B=R+1 ∨ R^2≤ B := by
    by_cases h : e=2
    · left; simp [B,h,geom_sum_two]
    · right
      exact Finset.single_le_sum (f:=fun i => R^i) (fun i _ => pow_nonneg hR0 i)
        (Finset.mem_range.mpr (by omega : 2< e))
  rw [Nat.totient_mul hP,Nat.totient_prime_pow hp (by decide : 0< 2),Nat.totient_prime hq,
      Nat.totient_mul hR,Nat.totient_prime_pow hr (by omega : 0< e+1),Nat.totient_prime hs] at hf
  have hφ := congrArg (fun z : ℕ => (z:ℤ)) hf
  push_cast [Nat.cast_sub hp.one_le,hq.one_le,hr.one_le,hs.one_le] at hφ
  simp only [pow_one] at hφ
  have hDef : P*(P+Q-1)=R^e*(R+S-1) := by
    dsimp [P,Q,R,S]
    rw [pow_succ (r:ℤ) e] at hφ
    linarith only [hφ]
  have hDefNat : p*(p+q-1)=r^e*(r+s-1) := by
    have hpn : 1≤ p+q := by have := hp.one_le; omega
    have hrn : 1≤ r+s := by have := hr.one_le; omega
    have H : ((p*(p+q-1):ℕ):ℤ)=((r^e*(r+s-1):ℕ):ℤ) := by
      push_cast [Nat.cast_sub hpn,Nat.cast_sub hrn]
      exact hDef
    exact_mod_cast H
  have hcp : p.Coprime (r^e) := (Nat.coprime_primes hp hr).mpr hpr |>.pow_right e
  have hdiv : p∣(r+s-1) := hcp.dvd_of_dvd_mul_left (by rw [←hDefNat]; exact dvd_mul_right p _)
  obtain ⟨k,hk⟩ := hdiv
  have hk₁ : 1≤ k := by
    have hr2 := hr.two_le
    by_contra hb
    have : k=0 := by omega
    simp [this] at hk
    omega
  have hK : R+S-1=P*(k:ℤ) := by
    have hrn : 1≤ r+s := by have := hr.one_le; omega
    have H := congrArg (fun z : ℕ => (z:ℤ)) hk
    push_cast [Nat.cast_sub hrn] at H
    exact H
  have hQ : Q=R^e*(k:ℤ)-P+1 := by
    rw [hK] at hDef
    have H : P*(P+Q-1)=P*(R^e*(k:ℤ)) := by linear_combination hDef
    have hP0 : P≠0 := by dsimp [P]; exact_mod_cast hp.ne_zero
    have H' := mul_left_cancel₀ hP0 H
    linarith only [H']
  have hS : S=P*(k:ℤ)-R+1 := by linarith only [hK]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hP,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hR,
    ArithmeticFunction.sigma_one_apply_prime_pow hp,
    ArithmeticFunction.sigma_one_apply_prime_pow hr,
    ←pow_one q,←pow_one s,ArithmeticFunction.sigma_one_apply_prime_pow hq,
    ArithmeticFunction.sigma_one_apply_prime_pow hs] at hg
  have hσ := congrArg (fun z : ℕ => (z:ℤ)) hg
  push_cast at hσ
  have hSig : (P^2+P+1)*(Q+1)+R^(e+1)*S=(A+R^(e+1))*(S+1)+P^2*Q := by
    dsimp [P,Q,R,S,A]
    rw [Finset.sum_range_succ (n:=e+1)] at hσ
    simp [Finset.sum_range_succ (n:=2),Finset.sum_range_succ (n:=1)] at hσ
    linarith only [hσ]
  have hSig' : (P+1)*Q+P^2+P+1=A*S+A+R^(e+1) := by linarith only [hSig]
  have hPow : R^(e+1)=(R-1)*A+1 := by
    have H := geom_sum_mul_add (R-1) (e+1)
    rw [sub_add_cancel] at H
    simpa [A,mul_comm] using H.symm
  rw [hPow,hQ,hS,hA,hBmul] at hSig'
  have hJ : (k:ℤ)*((R-P-1)*B+1)=R*B-P := by linarith only [hSig']
  exact no_geom_matching p r B k hp hr hskip hBtwo hShape (by exact_mod_cast hk₁) hJ

theorem no_odd_original_two_base_singleton (p q r s e : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hP : (p^2).Coprime q) (hR : (r^(e+1)).Coprime s)
    (hcop : (p^2*q).Coprime (r^(e+1)*s)) (hpo : Odd p) (hro : Odd r) (he : 2≤ e)
    (hf : (p^2*q).totient+r^(e+1)*s=(r^(e+1)*s).totient+p^2*q)
    (hg : ArithmeticFunction.sigma 1 (p^2*q)+r^(e+1)*s=
      ArithmeticFunction.sigma 1 (r^(e+1)*s)+p^2*q) : False := by
  have hpr : p≠r := by
    intro h
    subst r
    have h1 : p∣p^2*q := (dvd_pow_self p (by decide : 2≠0)).trans (dvd_mul_right _ _)
    have h2 : p∣p^(e+1)*s := (dvd_pow_self p (by omega : e+1≠0)).trans (dvd_mul_right _ _)
    have H := Nat.dvd_gcd h1 h2
    change (p^2*q).gcd (p^(e+1)*s)=1 at hcop
    rw [hcop] at H
    exact hp.not_dvd_one H
  have hs' : r≠p+1 := by obtain ⟨a,ha⟩ := hpo; obtain ⟨b,hb⟩ := hro; omega
  exact no_two_base_one_singleton p q r s e hp hq hr hs hP hR hpr hs' he hf hg

theorem repeated_two_base_obstruction (p r s W : ℤ)
    (hp : 5≤ p) (hr : 3≤ r) (_hrs : r≤ s) (hWp : p≤ W) (hWrs : r*s≤ W)
    (hrsplit : r≤ p-2 ∨ p+2≤ r)
    (hPow : p+2≤ r → (p+2)^4≤ W)
    (hC₀ : 0< W*(p*(r+s-1)-r*s))
    (hC₁ : W*(p*(r+s-1)-r*s)≤ p^3+12)
    (hSumSig : W*(4*p-(r+s-1))≤ p*(p+2)) : False := by
  have hp0 : 0< p := by omega
  have hW0 : 0< W := by omega
  have hc : 1≤ p*(r+s-1)-r*s := by
    by_contra hb
    have H := mul_nonpos_of_nonneg_of_nonpos hW0.le (show p*(r+s-1)-r*s≤ 0 by omega)
    linarith only [H,hC₀]
  rcases hrsplit with h | h
  · have hs : 2*p≤ s := by
      by_contra hb
      have hb' : p+2< 4*p-(r+s-1) := by omega
      have h₁ := mul_lt_mul_of_pos_left hb' hW0
      have h₂ := mul_le_mul_of_nonneg_right hWp (show 0≤ p+2 by omega)
      linarith only [hSumSig,h₁,h₂]
    have hgap : 0≤ p-r := by omega
    have hE : s*(p-r)≤ p*(r+s-1)-r*s := by
      nlinarith [mul_nonneg hp0.le (show 0≤ r-1 by omega)]
    have hWeight := mul_le_mul hWrs hE (mul_nonneg (by omega : 0≤ s) hgap) hW0.le
    have hh : p≤ r*(p-r) := by
      have H := mul_nonneg (show 0≤ r-2 by omega) (show 0≤ p-r-2 by omega)
      nlinarith only [H,hp]
    have hSquare := pow_le_pow_left₀ (show 0≤ 2*p by omega) hs 2
    have h₁ := mul_le_mul_of_nonneg_right hh (show 0≤ s^2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hSquare hp0.le
    have hP3 : 125≤ p^3 := by
      have H := pow_le_pow_left₀ (by decide : (0:ℤ)≤ 5) hp 3
      norm_num at H
      exact H
    linarith only [hWeight,hC₁,h₁,h₂,hP3]
  · have hh := hPow h
    have hC := mul_le_mul_of_nonneg_left hc hW0.le
    have h' : p^3+12<(p+2)^4 := by
      have h1 := mul_nonneg (show 0≤ p-1 by omega) (show 0≤ p^3 by positivity)
      have h2 := pow_nonneg hp0.le 2
      have h3 := pow_nonneg hp0.le 3
      linarith only [h1,h2,h3,hp]
    linarith only [hC,hC₁,hh,h']



theorem sigma_prime_top_three (r u : ℕ) (hr : r.Prime) :
    (r:ℤ)^u*((r:ℤ)^2+r+1)≤(ArithmeticFunction.sigma 1 (r^(u+2)):ℤ) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hr]
  push_cast
  let R : ℤ := r
  change R^u*(R^2+R+1)≤∑ i∈Finset.range (u+2+1), R^i
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have h := Finset.sum_nonneg (s:=Finset.range u) (f:=fun i => R^i)
    (fun i _ => pow_nonneg (show 0≤ R by dsimp [R]; positivity) i)
  rw [show u+2=u+1+1 by omega, pow_succ R (u+1), pow_succ R u]
  linarith only [h]

theorem no_original_two_base_both_repeated (p q r s u v : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp5 : 5≤ p) (hr3 : 3≤ r) (hrs : r≤ s) (hpo : Odd p) (hro : Odd r)
    (hP : (p^2).Coprime q) (hR : (r^(u+2)).Coprime (s^(v+2)))
    (hcop : (p^2*q).Coprime (r^(u+2)*s^(v+2))) (he : 2≤ u+v)
    (hgap : r^(u+2)*s^(v+2)+12=p^2*q ∨ p^2*q+12=r^(u+2)*s^(v+2))
    (hf : (p^2*q).totient+r^(u+2)*s^(v+2)=(r^(u+2)*s^(v+2)).totient+p^2*q)
    (hg : ArithmeticFunction.sigma 1 (p^2*q)+r^(u+2)*s^(v+2)=
      ArithmeticFunction.sigma 1 (r^(u+2)*s^(v+2))+p^2*q) : False := by
  let P : ℤ := p
  let Q : ℤ := q
  let R : ℤ := r
  let S : ℤ := s
  let n := p^2*q
  let m := r^(u+2)*s^(v+2)
  let W := R^(u+1)*S^(v+1)
  have HP : 5≤ P := by dsimp [P]; exact_mod_cast hp5
  have HQ : 2≤ Q := by dsimp [Q]; exact_mod_cast hq.two_le
  have HR : 3≤ R := by dsimp [R]; exact_mod_cast hr3
  have HRS : R≤ S := by dsimp [R,S]; exact_mod_cast hrs
  have hR0 : 0≤ R := by omega
  have hS0 : 0≤ S := by omega
  have hP0 : 0≤ P := by omega
  have hW : W=R^u*S^v*(R*S) := by dsimp [W]; rw [pow_succ R u,pow_succ S v]; ring
  have hMN : (m:ℤ)=W*(R*S) := by
    dsimp [m,W,R,S]
    push_cast
    rw [show u+2=u+1+1 by omega,show v+2=v+1+1 by omega,pow_succ (r:ℤ) (u+1),pow_succ (s:ℤ) (v+1)]
    ring
  have hNN : (n:ℤ)=P^2*Q := by dsimp [n,P,Q]
  have hC : (n:ℤ)-12≤ m ∧ (m:ℤ)≤ n+12 := by
    rcases hgap with h|h
    · have H : (m:ℤ)+12=n := by dsimp [m,n]; exact_mod_cast h
      omega
    · have H : (n:ℤ)+12=m := by dsimp [m,n]; exact_mod_cast h
      omega
  have HWR : R*S≤ W := by
    dsimp [W]
    exact mul_le_mul
      (by nth_rw 1 [←pow_one R]; exact pow_le_pow_right₀ (by omega) (by omega))
      (by nth_rw 1 [←pow_one S]; exact pow_le_pow_right₀ (by omega) (by omega))
      hS0 (by positivity)
  have hW0 : 0≤ W := by dsimp [W]; positivity
  have hM0 : P^2≤(m:ℤ) := by
    have H := hC.1
    rw [hNN] at H
    nlinarith only [H, sq_nonneg P, mul_nonneg (sq_nonneg P) (show 0≤ Q-2 by omega), HP]
  have HWP : P≤ W := by
    have H := mul_le_mul_of_nonneg_left HWR hW0
    rw [←hMN] at H
    by_contra hb
    have HH := pow_lt_pow_left₀ (show W< P by omega) hW0 (by decide : 2≠0)
    nlinarith only [H,HH,hM0]
  have hPow (H : P+2≤ R) : (P+2)^4≤ W := by
    dsimp [W]
    calc
      _ ≤ (P+2)^(u+v+2) := pow_le_pow_right₀ (by omega) (by omega)
      _ = (P+2)^(u+1)*(P+2)^(v+1) := by rw [←pow_add]; congr 1; omega
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by omega) H _)
          (pow_le_pow_left₀ (by omega) (H.trans HRS) _) (by positivity) (by positivity)
  have hf' : n.totient+m=m.totient+n := hf
  dsimp [m,n] at hf'
  rw [Nat.totient_mul hP,Nat.totient_prime_pow hp (by decide : 0< 2),Nat.totient_prime hq,
      Nat.totient_mul hR,Nat.totient_prime_pow hr (by omega : 0< u+2),
      Nat.totient_prime_pow hs (by omega : 0< v+2)] at hf'
  have hφ := congrArg (fun z : ℕ => (z:ℤ)) hf'
  push_cast [Nat.cast_sub hp.one_le,Nat.cast_sub hq.one_le,Nat.cast_sub hr.one_le,Nat.cast_sub hs.one_le] at hφ
  simp only [pow_one] at hφ
  have hD : P*(P+Q-1)=W*(R+S-1) := by
    change P*(P-1)*(Q-1)+(m:ℤ)=R^(u+1)*(R-1)*(S^(v+1)*(S-1))+(n:ℤ) at hφ
    rw [hMN,hNN] at hφ
    dsimp [W] at hφ ⊢
    linarith only [hφ]
  have hDef : W*(P*(R+S-1)-R*S)=P^2*(P-1)+(n:ℤ)-m := by
    have h := congrArg (fun z : ℤ => P*z) hD
    rw [hMN,hNN]
    linarith only [h]
  have hC0 : 0< W*(P*(R+S-1)-R*S) := by
    rw [hDef]
    have H := hC.2
    nlinarith only [H, HP, mul_nonneg (sq_nonneg P) (show 0≤ P-5 by omega)]
  have hC1 : W*(P*(R+S-1)-R*S)≤ P^3+12 := by
    rw [hDef]
    nlinarith only [hC.1,sq_nonneg P]
  let σ₁ := ArithmeticFunction.sigma 1
  have hσr := sigma_prime_top_three r u hr
  have hσs := sigma_prime_top_three s v hs
  change R^u*(R^2+R+1)≤(σ₁ (r^(u+2)):ℤ) at hσr
  change S^v*(S^2+S+1)≤(σ₁ (s^(v+2)):ℤ) at hσs
  have hZ : (m:ℤ)+W*(R+S+3)≤(σ₁ m:ℤ) := by
    have H := mul_le_mul hσr hσs (by positivity) (by positivity)
    have Rw : (σ₁ m:ℤ)=(σ₁ (r^(u+2)):ℤ)*(σ₁ (s^(v+2)):ℤ) := by
      dsimp [σ₁,m]
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hR]
      push_cast; rfl
    rw [←Rw] at H
    have H' : (m:ℤ)+W*(R+S+3)≤(R^u*(R^2+R+1))*(S^v*(S^2+S+1)) := by
      rw [hMN,hW]
      have hN : 0≤ R^u*S^v*((R-S)^2+R+S+1) := by positivity
      linarith only [hN]
    exact H'.trans H
  have hNσ : (σ₁ n:ℤ)=(P^2+P+1)*(Q+1) := by
    dsimp [σ₁,n,P,Q]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hP,
      ArithmeticFunction.sigma_one_apply_prime_pow hp, ←pow_one q,
      ArithmeticFunction.sigma_one_apply_prime_pow hq]
    push_cast
    simp [Finset.sum_range_succ]
    ring
  have hSig : (σ₁ m:ℤ)-(m:ℤ)=(P+1)*Q+P^2+P+1 := by
    have H : (σ₁ n:ℤ)+(m:ℤ)=(σ₁ m:ℤ)+(n:ℤ) := by dsimp [σ₁,n,m]; exact_mod_cast hg
    rw [hNσ,hNN] at H
    linarith only [H]
  have hSumSig : W*(4*P-(R+S-1))≤ P*(P+2) := by
    have H : W*(R+S+3)≤(P+1)*Q+P^2+P+1 := by linarith only [hZ,hSig]
    have H' := mul_le_mul_of_nonneg_left H hP0
    have HH := congrArg (fun z : ℤ => (P+1)*z) hD
    linarith only [H',HH]
  have rNe : r≠p := by
    intro heq
    subst r
    have h1 : p∣p^2*q := (dvd_pow_self p (by decide : 2≠0)).trans (dvd_mul_right _ _)
    have h2 : p∣p^(u+2)*s^(v+2) := (dvd_pow_self p (by omega : u+2≠0)).trans (dvd_mul_right _ _)
    have H := Nat.dvd_gcd h1 h2
    change (p^2*q).gcd (p^(u+2)*s^(v+2))=1 at hcop
    rw [hcop] at H
    exact hp.not_dvd_one H
  have hsplit : R≤ P-2 ∨ P+2≤ R := by
    dsimp [P,R]
    obtain ⟨j,hj⟩ := hpo
    obtain ⟨k,hk⟩ := hro
    omega
  exact repeated_two_base_obstruction P R S W HP HR HRS HWP HWR hsplit hPow hC0 hC1 hSumSig


theorem no_original_prime_power_partner (p q r a : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (ha : 0< a) (hP : (p^2).Coprime q) (hpr : p≠r)
    (hφ : (p^2*q).totient+r^a=(r^a).totient+p^2*q) : False := by
  have E := congrArg (fun z : ℕ => (z:ℤ)) hφ
  rw [Nat.totient_mul hP,Nat.totient_prime_pow hp (by decide : 0< 2),Nat.totient_prime hq,
      Nat.totient_prime_pow hr ha] at E
  push_cast [Nat.cast_sub hp.one_le,Nat.cast_sub hq.one_le,Nat.cast_sub hr.one_le] at E
  have hR : (r:ℤ)^a=(r:ℤ)^(a-1)*(r:ℤ) := by
    conv_lhs => rw [show a=(a-1)+1 by omega, pow_succ]
  rw [hR] at E
  have H : ((p*(p+q-1):ℕ):ℤ)=((r^(a-1):ℕ):ℤ) := by
    have H₀ : 1≤ p+q := by have := hp.one_le; omega
    push_cast [Nat.cast_sub H₀]
    simp only [pow_one] at E
    linarith only [E]
  have F : p*(p+q-1)=r^(a-1) := by exact_mod_cast H
  have hd : p∣(r^(a-1)) := by rw [←F]; exact dvd_mul_right p _
  exact hp.not_dvd_one ((Nat.coprime_primes hp hr).mpr hpr |>.pow_right (a-1) |>.dvd_of_dvd_mul_right
    (by simpa using hd : p∣(1:ℕ)*r^(a-1)))


theorem no_original_low_support (p q m : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hp5 : 5≤ p) (hpo : Odd p) (hmo : Odd m)
    (hP : (p^2).Coprime q) (hcop : (p^2*q).Coprime m)
    (hm : 0< m) (hsupp : m.primeFactors.card≤ 2) (hmany : 6≤ m.primeFactorsList.length)
    (hgap : m+12=p^2*q ∨ p^2*q+12=m)
    (hf : (p^2*q).totient+m=m.totient+p^2*q)
    (hg : ArithmeticFunction.sigma 1 (p^2*q)+m=ArithmeticFunction.sigma 1 m+p^2*q) : False := by
  let T := m.primeFactors
  have hProd := Nat.prod_factorization_pow_eq_self hm.ne'
  change (∏ t∈T,t^(m.factorization t))=m at hProd
  have hSet : m.primeFactorsList.toFinset=T := by
    ext x
    exact List.mem_toFinset.trans Nat.mem_primeFactors_iff_mem_primeFactorsList.symm
  have hL := List.sum_toFinset_count_eq_length m.primeFactorsList
  rw [hSet] at hL
  simp_rw [Nat.primeFactorsList_count_eq] at hL
  have prime (t : ℕ) (ht : t∈T) := Nat.prime_of_mem_primeFactors ht
  have pos (t : ℕ) (ht : t∈T) := (prime t ht).factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors ht)
  have odd (t : ℕ) (ht : t∈T) : Odd t := by
    obtain ⟨j,hj⟩ := hmo
    have Hm : m%2=1 := by omega
    have Ht : t%2=1 := by
      by_contra hb
      have hh : 2∣t := Nat.dvd_of_mod_eq_zero (by omega)
      have H := Nat.mod_eq_zero_of_dvd (hh.trans (Nat.dvd_of_mem_primeFactors ht))
      omega
    exact ⟨t/2, by omega⟩
  have diff (t : ℕ) (ht : t∈T) : p≠t := by
    intro ht'
    subst t
    have H := Nat.dvd_gcd ((dvd_pow_self p (by decide : 2≠0)).trans
      (dvd_mul_right (p^2) q)) (Nat.dvd_of_mem_primeFactors ht)
    change (p^2*q).gcd m=1 at hcop
    rw [hcop] at H
    exact hp.not_dvd_one H
  have hcard : T.card≤ 2 := hsupp
  by_cases h0 : T.card=0
  · have H := Finset.card_eq_zero.mp h0
    rw [H] at hL
    simp at hL
    omega
  by_cases h1 : T.card=1
  · obtain ⟨r,H⟩ := Finset.card_eq_one.mp h1
    have rr : r∈T := by simp [H]
    rw [H,Finset.prod_singleton] at hProd
    have hF := hf
    rw [←hProd] at hF
    exact no_original_prime_power_partner p q r (m.factorization r) hp hq (prime r rr)
      (pos r rr) hP (diff r rr) (by simpa only [hProd] using hF)
  have h2 : T.card=2 := by omega
  obtain ⟨r,s,hrs,H⟩ : ∃ r s, r< s ∧ T={r,s} := by
    obtain ⟨r,s,hn,hs⟩ := Finset.card_eq_two.mp h2
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨r,s,h,hs⟩
    · exact ⟨s,r,h,by simpa [Finset.pair_comm] using hs⟩
  let a := m.factorization r
  let b := m.factorization s
  have rr : r∈T := by simp [H]
  have ss : s∈T := by simp [H]
  have abr : 0< a := pos r rr
  have abs : 0< b := pos s ss
  have hExp : a+b=m.primeFactorsList.length := by simpa [H,hrs.ne,a,b] using hL
  have hM : r^a*s^b=m := by simpa [H,hrs.ne,a,b] using hProd
  have hc : (r^a).Coprime (s^b) := Nat.coprime_pow_primes _ _ (prime r rr) (prime s ss) hrs.ne
  by_cases ha : a=1
  · have hb : (b-1)+1=b := by omega
    have hV : s^(b-1+1)*r=m := by rw [hb,←hM,ha,pow_one,mul_comm]
    have hC : (s^(b-1+1)).Coprime r := by
      rw [hb,←pow_one r,←ha]
      exact hc.symm
    exact no_odd_original_two_base_singleton p q s r (b-1) hp hq (prime s ss) (prime r rr) hP hC
      (by simpa only [hV] using hcop) hpo (odd s ss) (by omega)
      (by simpa only [hV] using hf) (by simpa only [hV] using hg)
  by_cases hb : b=1
  · have ha' : (a-1)+1=a := by omega
    have hV : r^(a-1+1)*s=m := by rw [ha',←hM,hb,pow_one]
    have hC : (r^(a-1+1)).Coprime s := by
      rw [ha',←pow_one s,←hb]
      exact hc
    exact no_odd_original_two_base_singleton p q r s (a-1) hp hq (prime r rr) (prime s ss) hP hC
      (by simpa only [hV] using hcop) hpo (odd r rr) (by omega)
      (by simpa only [hV] using hf) (by simpa only [hV] using hg)
  have ha' : (a-2)+2=a := by omega
  have hb' : (b-2)+2=b := by omega
  have hV : r^(a-2+2)*s^(b-2+2)=m := by rwa [ha',hb']
  have hr3 : 3≤ r := by obtain ⟨j,hj⟩ := odd r rr; have := (prime r rr).two_le; omega
  exact no_original_two_base_both_repeated p q r s (a-2) (b-2) hp hq (prime r rr) (prime s ss) hp5
    hr3 hrs.le hpo (odd r rr) hP (by rwa [ha',hb']) (by simpa only [hV] using hcop) (by omega)
    (by simpa only [hV] using hgap) (by simpa only [hV] using hf) (by simpa only [hV] using hg)


end A056777.LowSupport
end

section

namespace A056777.SmallThree
open scoped BigOperators Nat
open ArithmeticFunction

theorem totient_mul_upper (d k : ℕ) : (d*k).totient≤ k*d.totient := by
  induction k using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul r a hr ih =>
    rw [show d*(r*a)=r*(d*a) by ring]
    by_cases h : r∣d*a
    · rw [Nat.totient_mul_of_prime_of_dvd hr h]
      rw [mul_assoc]
      exact Nat.mul_le_mul_left r ih
    · rw [Nat.totient_mul_of_prime_of_not_dvd hr h]
      rw [mul_assoc]
      exact Nat.mul_le_mul (Nat.sub_le _ _) ih

theorem no_five_deficit_coprime_six (n : ℕ) (hn : 1< n) (ho : Odd n) (h3 : n%3=2)
    (hD : n.totient+5=n) : False := by
  have hp : ¬n.Prime := by
    intro ht
    rw [Nat.totient_prime ht] at hD
    omega
  have hOdd : n%2=1 := by obtain ⟨j,hj⟩ := ho; omega
  have hSmall (r : ℕ) (hr : r.Prime) (hd : r∣n) : 5≤ r := by
    have H := hr.two_le
    by_contra hb
    interval_cases r <;> (have h := Nat.mod_eq_zero_of_dvd hd; omega)
  have hR := Nat.minFac_prime (by omega : n≠1)
  obtain ⟨a,ha⟩ := Nat.minFac_dvd n
  let r := n.minFac
  change n=r*a at ha
  have r5 : 5≤ r := hSmall r hR (Nat.minFac_dvd n)
  have a2 : 2≤ a := by
    by_contra hb
    have h : a=0 ∨ a=1 := by omega
    rcases h with rfl|rfl
    · simp at ha
      omega
    · rw [mul_one] at ha
      exact hp (ha.symm ▸ hR)
  have ha5 : 5≤ a := by
    obtain ⟨t,ht,htd⟩ := Nat.exists_prime_and_dvd (show a≠1 by omega)
    have H : a∣n := by rw [ha]; exact dvd_mul_left _ _
    exact (hSmall t ht (htd.trans H)).trans (Nat.le_of_dvd (by omega) htd)
  have hA := totient_mul_upper r a
  rw [←ha,Nat.totient_prime hR] at hA
  have hAZ : (n.totient:ℤ)≤(a:ℤ)*((r:ℤ)-1) := by
    have H := Int.ofNat_le.mpr hA
    push_cast [Nat.cast_sub hR.one_le] at H
    exact H
  have hDZ : (n.totient:ℤ)+5=(n:ℤ) := by exact_mod_cast hD
  have hNZ : (n:ℤ)=(r:ℤ)*(a:ℤ) := by exact_mod_cast ha
  have a5 : a=5 := by
    have H : (a:ℤ)≤ 5 := by linarith only [hAZ,hDZ,hNZ]
    exact le_antisymm (by exact_mod_cast H) ha5
  rw [a5] at ha
  have hB := totient_mul_upper 5 r
  rw [mul_comm 5 r,←ha,show Nat.totient 5=4 by decide] at hB
  have r5' : r=5 := by omega
  rw [r5'] at ha
  omega

theorem no_reverse_square_three (q m : ℕ) (hq : q.Prime) (hq5 : 5≤ q) (hqo : Odd q)
    (hg : m+12=3^2*q) (hf : m.totient+12=(3^2*q).totient) : False := by
  let x := 3*q-4
  have hm : m=3*x := by dsimp [x]; omega
  have hx : 1< x := by dsimp [x]; omega
  have hx3 : x%3=2 := by dsimp [x]; omega
  have hOdd : Odd x := by obtain ⟨j,hj⟩ := hqo; exact ⟨x/2, by dsimp [x] at *; omega⟩
  have hC : (3^2).Coprime q := by
    simpa using Nat.coprime_pow_primes 2 1 (by decide : Nat.Prime 3) hq (by omega : 3≠q)
  rw [hm,Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) (by intro h; have := Nat.mod_eq_zero_of_dvd h; omega),
      Nat.totient_mul hC,Nat.totient_prime_pow (by decide : Nat.Prime 3) (by decide : 0< 2),
      Nat.totient_prime hq] at hf
  have H : x.totient+5=x := by dsimp [x] at *; omega
  exact no_five_deficit_coprime_six x hx hOdd hx3 H

theorem saturated_three_totient (y : ℕ) (hy : 0< y) (h3 : 3∣y) :
    3*y.totient≤ 2*y ∧ (3*y.totient=2*y → ∃ e : ℕ, y=3^(e+1)) := by
  let k := y.factorization 3
  let z := ordCompl[3] y
  have hk : 0< k := (by decide : Nat.Prime 3).factorization_pos_of_dvd hy.ne' h3
  have hz : 0< z := Nat.ordCompl_pos 3 hy.ne'
  have hprod : 3^k*z=y := Nat.ordProj_mul_ordCompl_eq_self y 3
  have hc : (3^k).Coprime z := (Nat.coprime_ordCompl (by decide : Nat.Prime 3) hy.ne').pow_left k
  obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have he' : k=e+1 := he
  rw [he'] at hprod hc
  have ht : y.totient=(2*3^e)*z.totient := by
    rw [←hprod,Nat.totient_mul hc,Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)]
    simp only [show (3:ℕ)-1=2 by decide]
    ring
  have hY : y=3*(3^e)*z := by rw [←hprod,pow_succ]; ring
  have zL := Nat.totient_le z
  have hK : 0< 6*3^e := by positivity
  have hF : 3*y.totient=(6*3^e)*z.totient := by rw [ht]; ring
  have hG : 2*y=(6*3^e)*z := by rw [hY]; ring
  constructor
  · rw [hF,hG]; exact Nat.mul_le_mul_left _ zL
  · intro H
    rw [hF,hG] at H
    have H' := Nat.eq_of_mul_eq_mul_left hK H
    have hz1 : z=1 := by
      by_contra hb
      exact (Nat.ne_of_lt (Nat.totient_lt z (by omega))) H'
    exact ⟨e,by rw [hz1,mul_one] at hprod; exact hprod.symm⟩


theorem sigma_three_multiple_power (y : ℕ) (H : ∃ e : ℕ, y=3^(e+1)) :
    2*ArithmeticFunction.sigma 1 (3*y)+1=9*y := by
  obtain ⟨e,rfl⟩ := H
  rw [←pow_succ' (3:ℕ) (e+1),ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  have h := geom_sum_mul_add (2:ℕ) (e+3)
  change (∑ i∈Finset.range (e+3),(3:ℕ)^i)*2+1=3^(e+3) at h
  rw [mul_comm] at h
  convert h using 1
  norm_num [pow_succ]; ring

theorem no_reverse_three_q (p m : ℕ) (hp : p.Prime) (hp5 : 5≤ p) (hpo : Odd p)
    (hg : m+12=p^2*3) (hf : m.totient+12=(p^2*3).totient)
    (hs : ArithmeticFunction.sigma 1 m+12=ArithmeticFunction.sigma 1 (p^2*3)) : False := by
  let x := p-2
  let y := p+2
  let F := m.totient
  let C := ArithmeticFunction.sigma 1
  have hp3 : p%3≠0 := by
    intro hb
    have H := Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp |>.mp (Nat.dvd_of_mod_eq_zero hb)
    omega
  have hxy : x*y+4=p^2 := by
    have hxp : x+2=p := by dsimp [x]; omega
    dsimp [y]
    nlinarith only [congrArg (fun z : ℕ => z*(p+2)) hxp]
  have hM : m=3*(x*y) := by
    have H := congrArg (fun z : ℕ => 3*z) hxy
    nlinarith only [H,hg]
  have hXY3 : 3∣x*y := by
    have H : p^2%3=1 := by
      rw [pow_two,Nat.mul_mod]
      have h : p%3=1 ∨ p%3=2 := by omega
      rcases h with h|h <;> simp [h]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have h9 : 9∣m := by rw [hM]; exact Nat.mul_dvd_mul_left 3 hXY3
  have h6 : 6∣F := by
    have H := Nat.totient_dvd_of_dvd h9
    rwa [show Nat.totient 9=6 by decide] at H
  have hc : (p^2).Coprime 3 := by
    simpa using Nat.coprime_pow_primes 2 1 hp (by decide : Nat.Prime 3) (by omega : p≠3)
  have hPhi : F+12=2*p*(p-1) := by
    rw [Nat.totient_mul hc,Nat.totient_prime_pow hp (by decide : 0< 2),show Nat.totient 3=2 by decide] at hf
    dsimp [F]
    rw [show (2:ℕ)-1=1 by decide,pow_one] at hf
    rw [hf]
    ring
  have hp33 : p%3=1 := by
    have H : 3 ∣ 2*p*(p-1) := by
      rw [←hPhi]; exact Nat.dvd_add (dvd_trans (by decide : 3∣6) h6) (by decide)
    have H' : 3∣p*(p-1) := by
      rw [mul_assoc] at H
      exact ((by decide : Nat.Prime 3).dvd_mul.mp H).resolve_left (by decide)
    have H'' := ((by decide : Nat.Prime 3).dvd_mul.mp H').resolve_left (by
      intro hh; exact hp3 (Nat.mod_eq_zero_of_dvd hh))
    have HH := Nat.mod_eq_zero_of_dvd H''
    omega
  have hx1 : 1< x := by dsimp [x]; omega
  have hy0 : 0< y := by dsimp [y]; omega
  have hy3 : 3∣y := by apply Nat.dvd_of_mod_eq_zero; dsimp [y]; omega
  have hx3 : x.Coprime 3 := by
    apply ((by decide : Nat.Prime 3).coprime_iff_not_dvd).2 ?_ |>.symm
    intro H
    have hh := Nat.mod_eq_zero_of_dvd H
    dsimp [x] at hh
    omega
  have hxyC : x.Coprime y := by
    have H : y=x+4 := by dsimp [x,y]; omega
    have ho : Odd x := by obtain ⟨j,hj⟩ := hpo; exact ⟨x/2, by dsimp [x] at *; omega⟩
    rw [H,Nat.coprime_self_add_right]
    change x.Coprime (2^2)
    exact ho.coprime_two_right.pow_right 2
  have hM' : m=x*(3*y) := by rw [hM]; ring
  have hPhim : F=x.totient*(3*y.totient) := by
    dsimp [F]
    rw [hM',Nat.totient_mul (Nat.coprime_mul_iff_right.mpr ⟨hx3,hxyC⟩),
      Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 3) hy3]
  have hPhex : F=(x-1)*(2*y) := by
    let a := (p:ℤ)
    have H1 : (F:ℤ)+12=2*a*(a-1) := by
      have hh := congrArg (fun n : ℕ => (n:ℤ)) hPhi
      push_cast [Nat.cast_sub hp.one_le] at hh
      exact hh
    have X : (x:ℤ)=a-2 := by dsimp [a,x]; rw [Nat.cast_sub (by omega : 2≤ p)]; norm_num
    have Y : (y:ℤ)=a+2 := by dsimp [a,y]
    have h : (F:ℤ)=((x-1:ℕ):ℤ)*(2*(y:ℤ)) := by
      rw [Nat.cast_sub (by omega : 1≤ x),X,Y]
      norm_num only [Nat.cast_ofNat]
      linarith only [H1]
    exact_mod_cast h
  obtain ⟨B,hB⟩ := saturated_three_totient y hy0 hy3
  have A : x.totient≤ x-1 := Nat.le_sub_one_of_lt (Nat.totient_lt x hx1)
  have P : x.totient*(3*y.totient)=(x-1)*(2*y) := hPhim.symm.trans hPhex
  have hxE : x.totient=x-1 := by
    by_contra hb
    have H := mul_lt_mul_of_pos_right (lt_of_le_of_ne A hb) (show 0< 2*y by omega)
    have HH := Nat.mul_le_mul_left x.totient B
    omega
  have hyE : 3*y.totient=2*y := by
    rw [hxE] at P
    exact Nat.eq_of_mul_eq_mul_left (by omega) P
  have hxP := (Nat.totient_eq_iff_prime (by omega : 0< x)).mp hxE
  have hSigmaY := sigma_three_multiple_power y (hB hyE)
  have hSigmaX : C x=x+1 := by
    dsimp [C]
    rw [←pow_one x,ArithmeticFunction.sigma_one_apply_prime_pow hxP]
    simp [Finset.sum_range_succ,add_comm]
  have hSigmaM : C m=(x+1)*C (3*y) := by
    dsimp [C]
    rw [hM',ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (Nat.coprime_mul_iff_right.mpr ⟨hx3,hxyC⟩),hSigmaX]
  have hSigmaN : C (p^2*3)=4*(p^2+p+1) := by
    dsimp [C]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc,
      ArithmeticFunction.sigma_one_apply_prime_pow hp,show ArithmeticFunction.sigma 1 3=4 by decide]
    simp [Finset.sum_range_succ]
    ring
  change C m+12=C (p^2*3) at hs
  rw [hSigmaM,hSigmaN] at hs
  change 2*C (3*y)+1=9*y at hSigmaY
  have HH := congrArg (fun z : ℕ => (x+1)*z) hSigmaY
  have hPaux : (x:ℤ)+2=(p:ℤ) := by
    have H : x+2=p := by
      dsimp only [x]
      exact Nat.sub_add_cancel ((by decide : 2≤ 5).trans hp5)
    have hh := congrArg (fun z : ℕ => (z:ℤ)) H
    push_cast at hh
    exact hh
  have H1 := congrArg (fun z : ℕ => (z:ℤ)) HH
  have H2 := congrArg (fun z : ℕ => (z:ℤ)) hs
  push_cast at H1 H2
  have Hy : (y:ℤ)=(p:ℤ)+2 := by dsimp [y]
  rw [Hy] at H1
  have hPmul := congrArg (fun z : ℤ => z*(p:ℤ)) hPaux
  have hPz : (5:ℤ)≤ p := by exact_mod_cast hp5
  have hpSq : 25≤(p:ℤ)^2 := by
    have H := pow_le_pow_left₀ (by decide : (0:ℤ)≤ 5) hPz 2
    norm_num at H
    exact H
  linarith only [H1,H2,hPmul,hPaux,hpSq]


end A056777.SmallThree
end

section

namespace A056777
open ArithmeticFunction

theorem no_original_reverse_long_odd_squareprime (p q m : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q)
    (hpq : p≠q)
    (hmany : 6≤ m.primeFactorsList.length)
    (hg : m+12=p^2*q)
    (hf : m.totient+12=(p^2*q).totient)
    (hs : ArithmeticFunction.sigma 1 m+12=ArithmeticFunction.sigma 1 (p^2*q)) : False := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hPmod : p%2=1 := by obtain ⟨a,ha⟩ := hpo; omega
  have hQmod : q%2=1 := by obtain ⟨a,ha⟩ := hqo; omega
  by_cases h3p : p=3
  · subst p
    have H : 5≤ q := by omega
    exact SmallThree.no_reverse_square_three q m hq H hqo hg hf
  by_cases h3q : q=3
  · subst q
    have H : 5≤ p := by omega
    exact SmallThree.no_reverse_three_q p m hp H hpo hg hf hs
  have p5 : 5≤ p := by omega
  have q5 : 5≤ q := by omega
  have hOddP : Odd (p^2) := hpo.pow
  have hOddN : Odd (p^2*q) := hOddP.mul hqo
  have hmo : Odd m := by obtain ⟨j,hj⟩ := hOddN; exact ⟨m/2, by omega⟩
  have hm : 0< m := by
    by_contra hb
    have hh : m=0 := by omega
    simp [hh] at hmany
  have hC : (p^2).Coprime q := by
    simpa using Nat.coprime_pow_primes 2 1 hp hq hpq
  have hcop : (p^2*q).Coprime m := by
    apply Nat.coprime_of_dvd
    intro t ht hd hm
    have h12 : t∣12 := by
      have hh := Nat.dvd_sub hd hm
      rw [←hg] at hh
      simpa using hh
    have hEither : t=p ∨ t=q := by
      rcases ht.dvd_mul.mp hd with hd'|hd'
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq ht hp).mp (ht.dvd_of_dvd_pow hd'))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq ht hq).mp hd')
    rcases hEither with hr|hr
    · rw [hr] at h12
      have H := Nat.le_of_dvd (by decide : 0< 12) h12
      interval_cases p <;> norm_num at h12 <;> norm_num at hPmod
    · rw [hr] at h12
      have H := Nat.le_of_dvd (by decide : 0< 12) h12
      interval_cases q <;> norm_num at h12 <;> norm_num at hQmod
  by_cases h : 3≤ m.primeFactors.card
  · exact no_original_reverse_long_partner hp hq p5 q5 hpo hm hmo hC hcop h hmany hg hf hs
  · exact LowSupport.no_original_low_support p q m hp hq p5 hpo hmo hC hcop hm (by omega)
      hmany (Or.inl hg) (by omega) (by omega)

end A056777

end

section

namespace A056777.EvenLong
open scoped BigOperators
open ArithmeticFunction

private def S (n : ℕ) := ArithmeticFunction.sigma 1 n
private def E (n : ℕ) : ℤ := (S n:ℤ)+n.totient-2*(n:ℤ)

theorem sigma_at_least (n : ℕ) : n≤ S n := by
  by_cases hn : n=0
  · simp [hn,S]
  · unfold S
    rw [sigma_one_apply]
    apply Finset.single_le_sum (f:=id) (by intro i hi; exact Nat.zero_le _)
    exact Nat.mem_divisors_self _ hn

theorem sigma_scale_lower (a b : ℕ) (ha : a≠0) (hb : b≠0) : a*S b≤ S (a*b) := by
  unfold S
  simp only [sigma_one_apply]
  classical
  let f (z : ℕ) := a*z
  have IN : Function.Injective f := by
    intro x y h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) h
  have sub : b.divisors.image f ⊆ (a*b).divisors := by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hz
    exact Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left a (Nat.dvd_of_mem_divisors hd),mul_ne_zero ha hb⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg sub (f:=id) (by intro i hi hnot; exact Nat.zero_le _)
  rw [Finset.sum_image (fun x _ y _ h => IN h)] at h
  simpa [f,Finset.mul_sum] using h

theorem wide_prime_mul (p n : ℕ) (hp : p.Prime) (hn : n≠0) : (p:ℤ)*E n≤ E (p*n) := by
  have hS : (p:ℤ)*S n≤ S (p*n) := by exact_mod_cast sigma_scale_lower p n hp.ne_zero hn
  by_cases hd : p∣n
  · unfold E
    rw [Nat.totient_mul_of_prime_of_dvd hp hd]
    push_cast
    linarith only [hS]
  · have hc := hp.coprime_iff_not_dvd.mpr hd
    have H : S (p*n)=S p*S n := ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc
    have hP : S p=p+1 := by
      unfold S
      rw [←pow_one p,sigma_one_apply_prime_pow hp]
      simp [Finset.sum_range_succ,add_comm]
    rw [hP] at H
    have hF := Nat.totient_mul_of_prime_of_not_dvd hp hd
    have hA : (n.totient:ℤ)≤ S n := by exact_mod_cast (Nat.totient_le n).trans (sigma_at_least n)
    unfold E
    rw [H,hF]
    push_cast [Nat.cast_sub hp.one_le]
    linarith only [hA]

theorem wide_nonneg (n : ℕ) : 0≤ E n := by
  induction n using induction_on_primes with
  | zero => simp [E,S]
  | one => norm_num [E,S,sigma_one]
  | prime_mul p a hp ih =>
    by_cases h : a=0
    · simp [h,E,S]
    exact (mul_nonneg (by positivity) ih).trans (wide_prime_mul p a hp h)

theorem wide_prime_product (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : p≠q) :
    E (p*q)=2 := by
  have hc := (Nat.coprime_primes hp hq).mpr h
  have H (r : ℕ) (hr : Nat.Prime r) : S r=r+1 := by
    unfold S
    rw [←pow_one r,sigma_one_apply_prime_pow hr]
    simp [Finset.sum_range_succ,add_comm]
  unfold E
  have hs : S (p*q)=S p*S q := isMultiplicative_sigma.map_mul_of_coprime hc
  rw [hs,H p hp,H q hq,Nat.totient_mul hc,Nat.totient_prime hp,Nat.totient_prime hq]
  push_cast [Nat.cast_sub hp.one_le,Nat.cast_sub hq.one_le]
  ring

theorem wide_prime_square (p : ℕ) (hp : p.Prime) : E (p*p)=1 := by
  rw [←pow_two]
  unfold E S
  rw [sigma_one_apply_prime_pow hp,Nat.totient_prime_pow_succ hp]
  simp [Finset.sum_range_succ]
  push_cast [Nat.cast_sub hp.one_le]
  ring

theorem wide_product_tail (l : List ℕ) (n : ℕ) (hn : n≠0)
    (h : ∀ p∈l, p.Prime) : (l.prod:ℤ)*E n≤ E (l.prod*n) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := h p (by simp)
    have ht : ∀ t∈l,t.Prime := by intro t ht; exact h t (by simp [ht])
    have hn' : l.prod*n≠0 := by
      apply mul_ne_zero _ hn
      intro hh
      exact (ht 0 (List.prod_eq_zero_iff.mp hh)).ne_zero rfl
    rw [List.prod_cons,mul_assoc]
    rw [Nat.cast_mul,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih ht) (by positivity)).trans (wide_prime_mul p _ hp hn')

theorem wide_five_prime_factors (n : ℕ) (hn : n≠0) (h5 : 5≤ n.primeFactorsList.length) :
    8≤ E n := by
  generalize he : n.primeFactorsList = l at h5
  rcases l with _|⟨a,l⟩
  · simp at h5
  rcases l with _|⟨b,l⟩
  · simp at h5
  rcases l with _|⟨c,l⟩
  · simp at h5
  rcases l with _|⟨d,l⟩
  · simp at h5
  rcases l with _|⟨e,l⟩
  · simp at h5
  have pp (p : ℕ) (hp : p∈a::b::c::d::e::l) : p.Prime :=
    Nat.prime_of_mem_primeFactorsList (n:=n) (by rwa [he])
  have ha := pp a (by simp); have hb := pp b (by simp)
  have hc := pp c (by simp); have hd := pp d (by simp); have he' := pp e (by simp)
  have h2 : 1≤ E (a*b) := by
    by_cases hey : a=b
    · rw [hey,wide_prime_square b hb]
    · rw [wide_prime_product a b ha hb hey]; decide
  let L : List ℕ := c::d::e::l
  have hL : ∀ p∈L, p.Prime := by
    intro p hp
    apply pp p
    have hh : p∈c::d::e::l := hp
    simp [hh]
  have hprod : L.prod*(a*b)=n := by
    have H := Nat.prod_primeFactorsList hn
    rw [he] at H
    change a*(b*L.prod)=n at H
    simpa [mul_assoc,mul_comm,mul_left_comm] using H
  have hPos : 1≤ l.prod := by
    apply Nat.succ_le_of_lt
    apply Nat.pos_of_ne_zero
    intro hz
    have hx : 0∈l := List.prod_eq_zero_iff.mp hz
    exact (pp 0 (by simp [hx])).ne_zero rfl
  have hLB : 8≤ L.prod := by
    dsimp [L]
    calc
      8=2*(2*(2*1)) := by decide
      _≤_ := Nat.mul_le_mul hc.two_le (Nat.mul_le_mul hd.two_le (Nat.mul_le_mul he'.two_le hPos))
  have H := wide_product_tail L (a*b) (mul_ne_zero ha.ne_zero hb.ne_zero) hL
  rw [hprod] at H
  have hLZ : 8≤(L.prod:ℤ) := by exact_mod_cast hLB
  have hh := mul_le_mul_of_nonneg_left h2 (show 0≤(L.prod:ℤ) by positivity)
  linarith only [hLZ,hh,H]

theorem no_twice_odd_semiprime_long (p q m : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p≠q) (hpo : Odd p) (hqo : Odd q)
    (hl : 6≤ m.primeFactorsList.length)
    (hg : 2*(p*q)+12=m ∨ m+12=2*(p*q))
    (hf : (2*(p*q)).totient+m=m.totient+2*(p*q))
    (hs : S (2*(p*q))+m=S m+2*(p*q)) : False := by
  have hOdd := hpo.mul hqo
  have hm0 : m≠0 := by intro hm; simp [hm] at hl
  obtain ⟨y,hy⟩ : 2∣m := by
    apply Nat.dvd_of_mod_eq_zero
    rcases hg with h|h <;> omega
  have hy0 : y≠0 := by intro h; exact hm0 (by simp [hy,h])
  have yo : Odd y := by
    obtain ⟨a,ha⟩ := hOdd
    exact ⟨y/2, by rcases hg with h|h <;> omega⟩
  have hYL : 5≤ y.primeFactorsList.length := by
    have H := (Nat.perm_primeFactorsList_mul (by decide : (2:ℕ)≠0) hy0).length_eq
    rw [←hy,Nat.primeFactorsList_prime Nat.prime_two,List.length_append] at H
    simp only [List.length_cons,List.length_nil] at H
    omega
  have hs2 (u : ℕ) (hu : Odd u) : S (2*u)=3*S u := by
    have h := (isMultiplicative_sigma (k:=1)).map_mul_of_coprime hu.coprime_two_left
    change S (2*u)=S 2*S u at h
    simpa [show S 2=3 by decide] using h
  rw [hy,Nat.totient_two_mul_of_odd hOdd,Nat.totient_two_mul_of_odd yo] at hf
  rw [hy,hs2 _ hOdd,hs2 _ yo] at hs
  have Ebase := wide_prime_product p q hp hq hpq
  have EY := wide_five_prime_factors y hy0 hYL
  have hF := congrArg (fun z : ℕ => (z:ℤ)) hf
  have hS := congrArg (fun z : ℕ => (z:ℤ)) hs
  push_cast at hF hS
  unfold E at Ebase EY
  push_cast at Ebase EY
  rcases hg with h|h
  · rw [hy] at h
    have hG := congrArg (fun z : ℕ => (z:ℤ)) h
    push_cast at hG
    linarith only [hG,hF,hS,Ebase,EY]
  · rw [hy] at h
    have hG := congrArg (fun z : ℕ => (z:ℤ)) h
    push_cast at hG
    linarith only [hG,hF,hS,Ebase,EY]


theorem small_four_prime_reverse_sigma (p : ℕ) (hp : p≤ 35) (hpo : Odd p) :
    S (4*p-12)+12≠7*(p+1) := by
  have H : ∀ a : Fin 36, a.val%2=1 → S (4*a.val-12)+12≠7*(a.val+1) := by decide +kernel
  exact H ⟨p,by omega⟩ (Nat.odd_iff.mp hpo)

theorem no_four_times_odd_prime_long (p m : ℕ) (hp : p.Prime) (hpo : Odd p)
    (hl : 6≤ m.primeFactorsList.length)
    (hg : 4*p+12=m ∨ m+12=4*p)
    (hs : S (4*p)+m=S m+4*p) : False := by
  have hm0 : m≠0 := by intro hm; simp [hm] at hl
  have hc : Nat.Coprime 4 p := hpo.coprime_two_left.pow_left 2
  have hσp : S p=p+1 := by
    unfold S
    rw [←pow_one p,sigma_one_apply_prime_pow hp]
    simp [Finset.sum_range_succ,add_comm]
  have hσ4 : S (4*p)=7*(p+1) := by
    have H := (isMultiplicative_sigma (k:=1)).map_mul_of_coprime hc
    change S (4*p)=S 4*S p at H
    simpa [show S 4=7 by decide,hσp] using H
  have hpmod := Nat.odd_iff.mp hpo
  obtain ⟨v,hv⟩ : 8∣m := by
    apply Nat.dvd_of_mod_eq_zero
    rcases hg with h|h <;> omega
  have hv0 : v≠0 := by intro h; exact hm0 (by simp [hv,h])
  have HS := sigma_scale_lower v 8 hv0 (by decide)
  rw [show S 8=15 by decide,mul_comm v 8,←hv] at HS
  have B : 15*m≤ 8*S m := by
    have H := Nat.mul_le_mul_left 8 HS
    calc
      15*m=8*(v*15) := by rw [hv]; ring
      _≤_ := H
  rw [hσ4] at hs
  rcases hg with h|h
  · omega
  · have hp35 : p≤ 35 := by omega
    have hM : m=4*p-12 := by omega
    apply small_four_prime_reverse_sigma p hp35 hpo
    rw [←hM]
    omega

theorem two_len_mul (n : ℕ) (hn : n≠0) : (2*n).primeFactorsList.length=n.primeFactorsList.length+1 := by
  have H := (Nat.perm_primeFactorsList_mul (by decide : (2:ℕ)≠0) hn).length_eq
  rw [Nat.primeFactorsList_prime Nat.prime_two,List.length_append] at H
  simp at H
  omega

theorem one_factor_is_prime (n : ℕ) (hn : n≠0) (h1 : n.primeFactorsList.length=1) :
    n.Prime := by
  obtain ⟨r,H⟩ := List.length_eq_one_iff.mp h1
  have hr := Nat.prime_of_mem_primeFactorsList (n:=n) (p:=r) (by simp [H])
  have Hn := Nat.prod_primeFactorsList hn
  rw [H,List.prod_singleton] at Hn
  exact Hn ▸ hr

theorem two_factor_shape (n : ℕ) (hn : n≠0) (h2 : n.primeFactorsList.length=2) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ n=r*s := by
  generalize he : n.primeFactorsList = l at h2
  rcases l with _|⟨r,l⟩
  · simp at h2
  rcases l with _|⟨s,l⟩
  · simp at h2
  have he' : l=[] := by simpa using h2
  subst l
  have pp (p : ℕ) (hp : p∈[r,s]) : p.Prime :=
    Nat.prime_of_mem_primeFactorsList (n:=n) (by rwa [he])
  have H := Nat.prod_primeFactorsList hn
  rw [he] at H
  exact ⟨r,s,pp r (by simp),pp s (by simp),by simpa using H.symm⟩

theorem no_even_three_long (n m : ℕ) (hn3 : n.primeFactorsList.length=3)
    (hm6 : 6≤ m.primeFactorsList.length) (he : Even n)
    (hOddFactor : 1≤(n.primeFactors.filter fun p => p≠2 ∧ Odd (n.factorization p)).card)
    (hg : n+12=m ∨ m+12=n)
    (hf : n.totient+m=m.totient+n)
    (hs : S n+m=S m+n) : False := by
  have hn0 : n≠0 := by intro H; simp [H] at hn3
  obtain ⟨d,hd⟩ := even_iff_two_dvd.mp he
  have hd0 : d≠0 := by intro H; exact hn0 (by simp [hd,H])
  have hd2 : d.primeFactorsList.length=2 := by rw [hd,two_len_mul d hd0] at hn3; omega
  have hF : ∃ t∈n.primeFactors, t≠2 ∧ Odd (n.factorization t) := by
    have H := Finset.card_pos.mp (show 0<(n.primeFactors.filter fun p => p≠2 ∧ Odd (n.factorization p)).card by omega)
    obtain ⟨t,ht⟩ := H
    exact ⟨t,(Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2⟩
  by_cases hde : Even d
  · obtain ⟨p,hp⟩ := even_iff_two_dvd.mp hde
    have hp0 : p≠0 := by intro H; exact hd0 (by simp [hp,H])
    have hp1 : p.primeFactorsList.length=1 := by rw [hp,two_len_mul p hp0] at hd2; omega
    have hpp := one_factor_is_prime p hp0 hp1
    have hn : n=4*p := by rw [hd,hp]; ring
    have hn2 : p≠2 := by
      intro H; subst p
      obtain ⟨t,ht,ht2,_⟩ := hF
      have dd := Nat.dvd_of_mem_primeFactors ht
      rw [hn] at dd
      have htP := Nat.prime_of_mem_primeFactors ht
      have h8 : 4*2=2^3 := by decide
      rw [h8] at dd
      exact ht2 ((Nat.prime_dvd_prime_iff_eq htP Nat.prime_two).mp (htP.dvd_of_dvd_pow dd))
    have hpo : Odd p := hpp.odd_of_ne_two hn2
    rw [hn] at hg hs
    exact no_four_times_odd_prime_long p m hpp hpo hm6 hg hs
  have hdo : Odd d := Nat.not_even_iff_odd.mp hde
  obtain ⟨p,q,hp,hq,hPQ⟩ := two_factor_shape d hd0 hd2
  have ho : Odd (p*q) := hPQ ▸ hdo
  have hpo := (Nat.odd_mul.mp ho).1
  have hqo := (Nat.odd_mul.mp ho).2
  have hn : n=2*(p*q) := by rw [hd,hPQ]
  have hne : p≠q := by
    intro H
    subst q
    obtain ⟨t,ht,ht2,htOdd⟩ := hF
    have dd := Nat.dvd_of_mem_primeFactors ht
    have htP := Nat.prime_of_mem_primeFactors ht
    rw [hn,←pow_two] at dd
    have htp : t=p := (Nat.prime_dvd_prime_iff_eq htP hp).mp
      (htP.dvd_of_dvd_pow ((htP.dvd_mul.mp dd).resolve_left (by
        intro h; exact ht2 ((Nat.prime_dvd_prime_iff_eq htP Nat.prime_two).mp h))))
    subst t
    rw [hn,←pow_two,Nat.factorization_mul (by decide : (2:ℕ)≠0) (pow_ne_zero _ hp.ne_zero),
      Finsupp.add_apply,Nat.factorization_pow_self hp] at htOdd
    have hpx : Nat.factorization 2 p=0 := by
      rw [Nat.Prime.factorization Nat.prime_two,Finsupp.single_eq_of_ne]
      intro h
      have H := Nat.odd_iff.mp hpo
      omega
    rw [hpx,zero_add] at htOdd
    exact (by decide : ¬Odd (2:ℕ)) htOdd
  rw [hn] at hg hf hs
  exact no_twice_odd_semiprime_long p q m hp hq hne hpo hqo hm6 hg hf hs


theorem wide_long_root (m : ℕ) (hm : m≠0) (h6 : 6≤ m.primeFactorsList.length) :
    (m:ℤ)^2≤(E m)^3 := by
  generalize he : m.primeFactorsList=l at h6
  rcases l with _|⟨a,l⟩
  · simp at h6
  rcases l with _|⟨b,l⟩
  · simp at h6
  rcases l with _|⟨c,l⟩
  · simp at h6
  rcases l with _|⟨d,l⟩
  · simp at h6
  rcases l with _|⟨e,l⟩
  · simp at h6
  rcases l with _|⟨f,l⟩
  · simp at h6
  let L : List ℕ := c::d::e::f::l
  have H := (Nat.primeFactorsList_sorted m).pairwise
  rw [he] at H
  have hAB : a≤ b := (List.pairwise_cons.mp H).1 b (by simp)
  have hTail (t : ℕ) (ht : t∈L) : b≤ t := by
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp H).2).1 t ht
  have pp (p : ℕ) (hp : p∈a::b::L) : p.Prime :=
    Nat.prime_of_mem_primeFactorsList (n:=m) (by rwa [he])
  have ha := pp a (by simp); have hb := pp b (by simp)
  have hpL : ∀ p∈L,p.Prime := by
    intro p hp
    exact pp p (by simp [hp])
  have hprod : L.prod*(a*b)=m := by
    have H := Nat.prod_primeFactorsList hm
    rw [he] at H
    change a*(b*L.prod)=m at H
    simpa [mul_assoc,mul_comm,mul_left_comm] using H
  have hlpos : 1≤ l.prod := by
    apply Nat.succ_le_of_lt
    apply Nat.pos_of_ne_zero
    intro Hz
    have h0 := List.prod_eq_zero_iff.mp Hz
    exact (pp 0 (by simp [L,h0])).ne_zero rfl
  have hPow : b^4≤ L.prod := by
    have hc := hTail c (by simp [L])
    have hd := hTail d (by simp [L])
    have he' := hTail e (by simp [L])
    have hf := hTail f (by simp [L])
    dsimp [L]
    calc
      b^4=b*(b*(b*(b*1))) := by ring
      _≤_ := Nat.mul_le_mul hc (Nat.mul_le_mul hd (Nat.mul_le_mul he' (Nat.mul_le_mul hf hlpos)))
  have hAB' : a*b≤ b^2 := by rw [pow_two]; exact Nat.mul_le_mul_right b hAB
  have hRoot : m^2≤ L.prod^3 := by
    rw [←hprod]
    calc
      (L.prod*(a*b))^2 = L.prod^2*(a*b)^2 := by ring
      _≤ L.prod^2*(b^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hAB' 2)
      _=L.prod^2*b^4 := by ring
      _≤ L.prod^2*L.prod := Nat.mul_le_mul_left _ hPow
      _=L.prod^3 := by ring
  have h2 : 1≤ E (a*b) := by
    by_cases h : a=b
    · rw [h,wide_prime_square b hb]
    · rw [wide_prime_product a b ha hb h]; decide
  have hE := wide_product_tail L (a*b) (mul_ne_zero ha.ne_zero hb.ne_zero) hpL
  rw [hprod] at hE
  have hnE : (L.prod:ℤ)≤ E m := by
    have H := mul_le_mul_of_nonneg_left h2 (show 0≤(L.prod:ℤ) by positivity)
    linarith only [H,hE]
  have hR : (m:ℤ)^2≤(L.prod:ℤ)^3 := by exact_mod_cast hRoot
  exact hR.trans (pow_le_pow_left₀ (by positivity) hnE 3)

theorem wide_prime_cube (p : ℕ) (hp : p.Prime) : E (p^3)=(p:ℤ)+1 := by
  unfold E S
  rw [sigma_one_apply_prime_pow hp,Nat.totient_prime_pow_succ hp]
  simp [Finset.sum_range_succ]
  push_cast [Nat.cast_sub hp.one_le]
  ring

theorem no_original_cube_long (p m : ℕ) (hp : p.Prime) (hp3 : 3≤ p)
    (h6 : 6≤ m.primeFactorsList.length)
    (hg : p^3+12=m ∨ m+12=p^3)
    (hf : (p^3).totient+m=m.totient+p^3)
    (hs : S (p^3)+m=S m+p^3) : False := by
  have hm : m≠0 := by intro H; simp [H] at h6
  have H := wide_long_root m hm h6
  have HF := congrArg (fun z : ℕ => (z:ℤ)) hf
  have HS := congrArg (fun z : ℕ => (z:ℤ)) hs
  push_cast at HF HS
  have hE : E m=E (p^3) := by unfold E; push_cast; linarith only [HF,HS]
  rw [hE,wide_prime_cube p hp] at H
  have hPP : p^2+12≤ p^3 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hp3
    have K : (3+k)^3=(3+k)^2+12+(k^3+8*k^2+21*k+6) := by ring
    rw [K]; omega
  have hPP' : (p+1)^3< p^4 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hp3
    have K : (3+k)^4=((3+k)+1)^3+(k^4+11*k^3+42*k^2+60*k+17) := by ring
    rw [K]; omega
  have hM : p^2≤ m := by rcases hg with h|h <;> omega
  have hPowers : ((p^2)^2:ℕ)≤ m^2 := Nat.pow_le_pow_left hM 2
  have HN : m^2≤(p+1)^3 := by exact_mod_cast H
  have H' : p^4≤(p+1)^3 := by
    rw [show p^4=(p^2)^2 by ring]
    exact hPowers.trans HN
  exact (not_le_of_gt hPP') H'

theorem short_three_shape (n : ℕ) (h3 : n.primeFactorsList.length=3) :
    Squarefree n ∨ (∃ p : ℕ, p.Prime ∧ n=p^3) ∨
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ n=p^2*q := by
  have hn : n≠0 := by intro H; simp [H] at h3
  generalize he : n.primeFactorsList=l at h3
  rcases l with _|⟨a,l⟩
  · simp at h3
  rcases l with _|⟨b,l⟩
  · simp at h3
  rcases l with _|⟨c,l⟩
  · simp at h3
  have hNil : l=[] := by simpa using h3
  subst l
  have pp (p : ℕ) (hp : p∈[a,b,c]) : p.Prime :=
    Nat.prime_of_mem_primeFactorsList (n:=n) (by rwa [he])
  have ha := pp a (by simp); have hb := pp b (by simp); have hc := pp c (by simp)
  have H := Nat.prod_primeFactorsList hn
  rw [he] at H
  have hN : n=a*b*c := by simpa [mul_assoc] using H.symm
  by_cases hab : a=b
  · by_cases hac : a=c
    · exact Or.inr (Or.inl ⟨a,ha,by rw [hN,←hab,←hac]; ring⟩)
    · exact Or.inr (Or.inr ⟨a,c,ha,hc,hac,by rw [hN,←hab]; ring⟩)
  by_cases hac : a=c
  · exact Or.inr (Or.inr ⟨a,b,ha,hb,hab,by rw [hN,←hac]; ring⟩)
  by_cases hbc : b=c
  · exact Or.inr (Or.inr ⟨b,a,hb,ha,Ne.symm hab,by rw [hN,←hbc]; ring⟩)
  left
  exact (Nat.squarefree_iff_nodup_primeFactorsList hn).mpr (by simp [he,hab,hac,hbc])



end A056777.EvenLong
end

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H1_R1
open Nat OeisA56777

/-- The odd cases with the smaller endpoint having three factors. -/
def H1 : Prop :=
  ∀ n : ℕ, A n → Odd n →
    n.primeFactorsList.length = 3 → 6 ≤ (n + 12).primeFactorsList.length →
    (¬ ∃ p : ℕ, p.Prime ∧ n=p^3) →
    (¬ Squarefree n ∨ ¬ Squarefree (n + 12)) →
    1 ≤ (n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)).card →
    1 ≤ ((n + 12).primeFactors.filter fun p =>
      p ≠ 2 ∧ Odd ((n + 12).factorization p)).card →
    ((n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)).card ≤ 2 ∨
      ((n + 12).primeFactors.filter fun p =>
        p ≠ 2 ∧ Odd ((n + 12).factorization p)).card ≤ 2) →
    False

/-- The odd cases with a squarefree three-factor larger endpoint. -/
def H2 : Prop :=
  ∀ n : ℕ, A n → Odd n →
    (n + 12).primeFactorsList.length = 3 → 6 ≤ n.primeFactorsList.length →
    Squarefree (n+12) →
    (¬ Squarefree n ∨ ¬ Squarefree (n + 12)) →
    1 ≤ (n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)).card →
    1 ≤ ((n + 12).primeFactors.filter fun p =>
      p ≠ 2 ∧ Odd ((n + 12).factorization p)).card →
    ((n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)).card ≤ 2 ∨
      ((n + 12).primeFactors.filter fun p =>
        p ≠ 2 ∧ Odd ((n + 12).factorization p)).card ≤ 2) →
    False

theorem main : H1 → H2 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1.H1 := by
  intro hforward hreverse n hn hlen hsf ha hb hc
  by_cases he : Even n
  · have hφ := hn.2.2.1
    have hσ := hn.2.2.2
    have hF : n.totient+(n+12)=(n+12).totient+n := by omega
    have hS : ArithmeticFunction.sigma 1 n+(n+12)=ArithmeticFunction.sigma 1 (n+12)+n := by omega
    rcases hlen with ⟨hl,hm⟩ | ⟨hl,hm⟩
    · exact _root_.A056777.EvenLong.no_even_three_long n (n+12) hl hm he ha (Or.inl rfl) hF hS
    · have hEven : Even (n+12) := he.add (by decide : Even (12:ℕ))
      exact _root_.A056777.EvenLong.no_even_three_long (n+12) n hl hm hEven hb (Or.inr rfl) hF.symm hS.symm
  have ho : Odd n := Nat.not_even_iff_odd.mp he
  have ho' : Odd (n+12) := by
    obtain ⟨a,ha'⟩ := ho
    exact ⟨a+6, by omega⟩
  have hφ := hn.2.2.1
  have hσ := hn.2.2.2
  have hF : n.totient+(n+12)=(n+12).totient+n := by omega
  have hS : ArithmeticFunction.sigma 1 n+(n+12)=ArithmeticFunction.sigma 1 (n+12)+n := by omega
  have cube_odd (p : ℕ) (hp : p.Prime) (h : Odd (p^3)) : 3≤ p := by
    have H := Nat.odd_iff.mp ((Nat.odd_pow_iff (by decide : (3:ℕ)≠0)).mp h)
    have H' := hp.two_le
    omega
  rcases hlen with ⟨hl,hm⟩ | ⟨hl,hm⟩
  · have noCube : ¬∃ p : ℕ, p.Prime ∧ n=p^3 := by
      rintro ⟨p,hp,H⟩
      have hp3 := cube_odd p hp (H ▸ ho)
      have hF' : (p^3).totient+(n+12)=(n+12).totient+p^3 := by simpa only [← H] using hF
      have hS' : ArithmeticFunction.sigma 1 (p^3)+(n+12)=ArithmeticFunction.sigma 1 (n+12)+p^3 := by
        simpa only [← H] using hS
      exact _root_.A056777.EvenLong.no_original_cube_long p (n+12) hp hp3 hm
        (Or.inl (congrArg (fun z : ℕ => z+12) H.symm)) hF' hS'
    exact hforward n hn ho hl hm noCube hsf ha hb hc
  rcases _root_.A056777.EvenLong.short_three_shape (n+12) hl with hqf | ⟨p,hp,H⟩ | ⟨p,q,hp,hq,hpq,hgap⟩
  · exact hreverse n hn ho hl hm hqf hsf ha hb hc
  · have hp3 := cube_odd p hp (H ▸ ho')
    have hF' : (p^3).totient+n=n.totient+p^3 := by simpa only [← H] using hF.symm
    have hS' : ArithmeticFunction.sigma 1 (p^3)+n=ArithmeticFunction.sigma 1 n+p^3 := by
      simpa only [← H] using hS.symm
    exact _root_.A056777.EvenLong.no_original_cube_long p n hp hp3 hm (Or.inr H) hF' hS'
  · have Hodd : Odd (p^2*q) := hgap ▸ ho'
    have hpo : Odd p := (Nat.odd_pow_iff (by decide : (2:ℕ)≠0)).mp (Nat.odd_mul.mp Hodd).1
    have hqo : Odd q := (Nat.odd_mul.mp Hodd).2
    rw [hgap] at hφ hσ
    exact _root_.A056777.no_original_reverse_long_odd_squareprime p q n hp hq hpo hqo hpq hm hgap hφ.symm hσ.symm

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H1_R1

