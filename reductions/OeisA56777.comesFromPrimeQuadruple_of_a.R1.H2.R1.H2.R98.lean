import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1
/-!
Focused independent reduction of the normalized close two-square sector.
Credit: @para1lel, PR #355576, for the preceding repeat/residue restrictions;
this result treats the remaining two-square carrier quotient, not the
squarefree, one-square, or one-cube branches. Related work: @eruannaarte,
PR #400643, independently obtains the two-square shape and a base bound
above 10000 (same parent, currently open). We make no priority claim for
those overlapping reductions. The new conclusions concern strict
simple-prime separation, the cofactor mass, the upper prime's sixth-power
separation, and a sharper retained defect inequality. The strict gap
criterion and defect assumptions are those derived in our earlier local
verified work; no open conclusion from either PR is assumed. R158
bootstraps the same strict cofactor and sharp defect bounds for all
ordered two-square shapes with upper base at least 4096, without
assuming a close gap, carrier quotient, support cap or old defect.
The overlapping known dyadic carrier is rederived only as a tool.
Exact gcd structure, modular uniqueness for the cofactor and upper
prime, and strict prime order are also proved. R160 complements the
retained Cauchy estimate by the exact reverse inequality and a positive
second symmetric-moment polynomial. This excludes square-root windows
for the upper repeated prime and for the lower gap from its carrier
quotient. The two sets of odd cofactor residues give a stronger dyadic
exponent, with an explicit unique Hensel root. R162 also gives exact dyadic valuation trichotomy and a normalized mod-4 quotient in the all-one residue class. R164 independently rederives the ternary parity and mod-nine facts already present in @eruannaarte PR #400643 (no priority claim). The new support-dependent mass and gap bounds below retain the exact cofactor cardinality rather than fixed error exponents. These restrictions are
not a resolution of the full two-square sector.
Source: https://oeis.org/A056777
-/
open scoped BigOperators ArithmeticFunction.sigma
open ArithmeticFunction
/-! Quarter-gap strengthening: every broad ordered two-square witness now satisfies
4E < (p-r)q, d<7B, and d>256k. We exclude the entire small gap d≤256k,
using k≤32 and 1365 CRT-lifted quotient rows of the gap polynomial.
The finite certificate checks only exact product decompositions, not primality
of the polynomial factors. Two candidate lower bases survive, but the
ternary congruence and the necessary large upper prime eliminate them.
The full conjecture remains open. -/
namespace Pair78
private def carrier150 (r:ℕ):ℕ:=r^2*(r-1)+6*r+6
private def composite150 (n:ℕ):Bool :=
  (List.range 110).any fun i=>n%(i+2)==0

private theorem prime_not_composite150 {n:ℕ} (hn:n.Prime) (hN:512 ≤ n):
    composite150 n=false := by
  unfold composite150
  rw[List.any_eq_false]
  intro i hi
  intro E
  have H:=Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp E)
  have hI:=List.mem_range.mp hi
  rcases (Nat.dvd_prime hn).mp H with H|H <;> omega

private def nearEntry150 (r p B:ℕ):Bool :=
  let A:=carrier150 r
  let q:=A/(p*B)
  decide (A%(p*B)≠0 ∨ q≤p ∨ q%6≠5 ∨ (p-r)*q≤r*(p-1) ∨
    2*r*(p-1)≤(p-r)*q ∨ composite150 q=true)


end Pair78
namespace Pair78

private def carrier152 (r:ℕ):ℕ:=r^2*(r-1)+6*r+6
private def factor152 (e:ℕ):ℕ:=36*e^3+6*e^2+6*e-1

/-- Rational bootstrap: an upper bound p/r≤a/l yields a smaller
bound on the difference in terms of the carrier quotient. -/
theorem gap_ratio152 {r p B a l c:ℕ} (hr:4096≤r) (hB:0<B) (hl:0<l)
    (hp:l*p≤a*r) (hConst:200*a^2≤99*c*l^2)
    (hHi:(p-r)*carrier152 r<2*r*p*(p-1)*B):
    p-r<c*B := by
  have hA:99*r^3≤100*carrier152 r:=by
    have H:100*r^2≤r^3:=by
      have E:=Nat.mul_le_mul_right (r^2) (show 100≤r by omega)
      nlinarith only[E]
    have R:r^2*(r-1)+r^2=r^3:=by rw[←Nat.mul_succ,show (r-1).succ=r by omega,pow_succ] <;> ring
    dsimp[carrier152]
    nlinarith only[R,H]
  have hP:l^2*p*(p-1)≤a^2*r^2:=by
    have H:=Nat.mul_le_mul hp (show l*(p-1)≤a*r from (Nat.mul_le_mul_left l (Nat.sub_le _ _)).trans hp)
    nlinarith only[H]
  have hScale:0<100*l^2:=Nat.mul_pos (by decide) (pow_pos hl _)
  have hHi':=Nat.mul_lt_mul_of_pos_left hHi hScale
  have hP':=Nat.mul_le_mul_left (200*r*B) hP
  have hCo':=Nat.mul_le_mul_right (r^3*B) hConst
  by_contra! h
  have hA':=Nat.mul_le_mul_left (l^2*(p-r)) hA
  have hD':=Nat.mul_le_mul_left (99*l^2*r^3) h
  nlinarith only[hHi',hP',hCo',hA',hD']

/-- For quotients at most 250 the general factor-19 bound bootstraps
to factor four, uniformly in the initially unbounded upper base. -/
theorem small_gap152 {r p B:ℕ} (hr:4096≤r) (hrp:r<p) (hB:0<B) (hBmax:B≤250)
    (hGap:p-r<19*B) (hHi:(p-r)*carrier152 r<2*r*p*(p-1)*B):
    p-r<4*B := by
  have hP1:4*p≤9*r:=by omega
  have E1:=gap_ratio152 hr hB (by decide:0<4) hP1 (by decide:200*9^2≤99*11*4^2) hHi
  have hP2:4*p≤7*r:=by omega
  have E2:=gap_ratio152 hr hB (by decide:0<4) hP2 (by decide:200*7^2≤99*7*4^2) hHi
  have hP3:2*p≤3*r:=by omega
  have E3:=gap_ratio152 hr hB (by decide:0<2) hP3 (by decide:200*3^2≤99*5*2^2) hHi
  have hP4:3*p≤4*r:=by omega
  exact gap_ratio152 hr hB (by decide:0<3) hP4 (by decide:200*4^2≤99*4*3^2) hHi

private theorem factor_identity152 {e:ℕ} (he:0<e):
    (6*e)^3+(6*e)^2+6*(6*e)-6=6*factor152 e := by
  have hE:1≤36*e^3+6*e^2+6*e:=by
    have H:0<e^3:=pow_pos he _
    omega
  have hF:6≤(6*e)^3+(6*e)^2+6*(6*e):=by omega
  have A:=Nat.sub_add_cancel hE
  have B:=Nat.sub_add_cancel hF
  dsimp[factor152]
  nlinarith only[A,B]

private theorem factor_pos152 {e:ℕ} (he:0<e):0<factor152 e:=by
  dsimp[factor152]
  have H:0<e^3:=pow_pos he _
  omega

private theorem residue_table152 :
    ∀ a t:Fin 24,
      ((11+6*a.val)*t.val+1)%24=(36*a.val^3+6*a.val^2+6*a.val)%24 →
      t.val=(if a.val%2=0 then 13 else 7) := by decide

/-- Remove the factor six and lift the complementary quotient modulo
24. This reduces the exact finite search by a factor of twenty-four. -/
theorem factor_quotient152 {r p e:ℕ} (hr:4096≤r) (hp:p.Prime)
    (he:0<e) (hr24:r%24=11) (hP:p=r+6*e)
    (hD:p∣(6*e)^3+(6*e)^2+6*(6*e)-6):
    let t:=factor152 e/p
    0<t ∧ p*t=factor152 e ∧ t≤factor152 e/(4096+6*e) ∧
      t%24=(if e%2=0 then 13 else 7) := by
  let G:=factor152 e
  let t:=G/p
  have hC:p.Coprime 6:=hp.coprime_iff_not_dvd.mpr (fun H=>by have:=Nat.le_of_dvd (by decide:0<6) H;omega)
  rw[factor_identity152 he] at hD
  have hDP:p∣G:=hC.dvd_of_dvd_mul_left hD
  have hProd:p*t=G:=by dsimp[t];exact Nat.mul_div_cancel' hDP
  have ht:0<t:=Nat.pos_of_ne_zero (fun E=>by rw[E,mul_zero] at hProd;exact (factor_pos152 he).ne' hProd.symm)
  have htBound:t≤G/(4096+6*e):=by
    exact Nat.div_le_div_left (by omega:4096+6*e≤p) (by omega)
  have hG1:G+1=36*e^3+6*e^2+6*e:=by
    dsimp[G,factor152]
    have H:0<e^3:=pow_pos he _
    omega
  let a:=e%24
  let v:=t%24
  have hA:a<24:=Nat.mod_lt _ (by decide)
  have hV:v<24:=Nat.mod_lt _ (by decide)
  have hEM:a≡e [MOD 24]:=Nat.mod_modEq e 24
  have hRM:(11:ℕ)≡r [MOD 24]:=by change 11%24=r%24;omega
  have hPM:11+6*a≡p [MOD 24]:=by rw[hP];exact hRM.add ((Nat.ModEq.refl 6).mul hEM)
  have hL:= (hPM.mul (Nat.mod_modEq t 24)).add (Nat.ModEq.refl 1)
  rw[hProd,hG1] at hL
  have hPoly:36*a^3+6*a^2+6*a≡36*e^3+6*e^2+6*e [MOD 24]:=
    (((Nat.ModEq.refl 36).mul (hEM.pow 3)).add ((Nat.ModEq.refl 6).mul (hEM.pow 2))).add ((Nat.ModEq.refl 6).mul hEM)
  have hEq:((11+6*a)*v+1)%24=(36*a^3+6*a^2+6*a)%24:=hL.trans hPoly.symm
  have hR:=residue_table152 ⟨a,hA⟩ ⟨v,hV⟩ hEq
  change v=(if a%2=0 then 13 else 7) at hR
  have hParity:a%2=e%2:=by dsimp[a];omega
  rw[hParity] at hR
  exact ⟨ht,hProd,htBound,hR⟩

end Pair78

namespace Pair78

private def residue152 (e:ℕ):ℕ:=if e%2=0 then 13 else 7
private def smallBEntry152 (r p B:ℕ):Bool :=
  if r≤B ∨ p-r≤B ∨ 4*B≤p-r then true else nearEntry150 r p B

private def factorEntry152 (e j:ℕ):Bool :=
  let t:=residue152 e+24*j
  let G:=factor152 e
  let p:=G/t
  let r:=p-6*e
  if e=0 ∨ G%t≠0 ∨ r<4096 ∨ r%24≠11 ∨ p%6≠5 ∨ 3*r≤p ∨
      composite150 r=true ∨ composite150 p=true then true
  else (List.range 21).all fun l=>smallBEntry152 r p (10+12*l)

private def factorRow152 (e:ℕ):Bool :=
  (List.range (factor152 e/(4096+6*e)/24+1)).all fun j=>factorEntry152 e j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem factor_block152 (b:ℕ) (hb:b<21):
    (List.range 8).all (fun i=>factorRow152 (8*b+i))=true := by
  interval_cases b <;> decide

private theorem factor_table152 :
    (List.range 21).all (fun b=>(List.range 8).all fun i=>factorRow152 (8*b+i))=true := by
  exact List.all_eq_true.mpr (fun b hb=>factor_block152 b (List.mem_range.mp hb))

/-- The factorisation of the bounded cubic gap, checked through its
complementary quotient, excludes every carrier quotient up to 250.
No bound on the upper prime is assumed beyond the established lower
threshold; the gap bound supplies an effective finite search. -/
theorem no_small_B152 {r p q B:ℕ} (hr:r.Prime) (hp:p.Prime) (hq:q.Prime)
    (hR:4096≤r) (hr24:r%24=11) (hrp:r<p) (hpq:p<q)
    (hp3:p<3*r) (hp6:p%6=5) (hq6:q%6=5)
    (hB:0<B) (hBmax:B≤250) (hB12:B%12=10) (hBr:B<r) (hBd:B<p-r)
    (hD:p∣(p-r)^3+(p-r)^2+6*(p-r)-6)
    (hGap:p-r<4*B) (hBM:B*(p*q)=carrier152 r)
    (hLo:r*(p-1)<(p-r)*q) (hHi:(p-r)*q<2*r*(p-1)):False := by
  let e:=(p-r)/6
  have hDE:p-r=6*e:=by dsimp[e];omega
  have hP:p=r+6*e:=by omega
  have he:0<e:=by omega
  have heB:e<167:=by omega
  have hD':p∣(6*e)^3+(6*e)^2+6*(6*e)-6:=by simpa only[←hDE] using hD
  let t:=factor152 e/p
  obtain ⟨ht,hProd,hTbound,hRes⟩:=factor_quotient152 hR hp he hr24 hP hD'
  change 0<t at ht
  change p*t=factor152 e at hProd
  change t≤factor152 e/(4096+6*e) at hTbound
  change t%24=residue152 e at hRes
  let j:=t/24
  let l:=B/12
  have hTE:t=residue152 e+24*j:=by dsimp[j];omega
  have hBE:B=10+12*l:=by dsimp[l];omega
  have hj:j<factor152 e/(4096+6*e)/24+1:=by dsimp[j];omega
  have hl:l<21:=by dsimp[l];omega
  have hBlock:e/8<21:=by omega
  have hRow:=(List.all_eq_true.mp (List.all_eq_true.mp factor_table152 (e/8) (List.mem_range.mpr hBlock)))
    (e%8) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hEE:8*(e/8)+e%8=e:=by omega
  rw[hEE] at hRow
  have hEntry:factorEntry152 e j=true:=(List.all_eq_true.mp hRow) _ (List.mem_range.mpr hj)
  have hPdiv:factor152 e/t=p:=by rw[←hProd,Nat.mul_div_cancel _ ht]
  have hPmod:factor152 e%t=0:=by rw[←hProd,Nat.mul_mod_left]
  have hR':p-6*e=r:=by omega
  have hRc:=prime_not_composite150 hr (by omega)
  have hPc:=prime_not_composite150 hp (by omega)
  have hQc:=prime_not_composite150 hq (by omega)
  have hAll:(List.range 21).all (fun l=>smallBEntry152 r p (10+12*l))=true:=by
    simp only[factorEntry152,←hTE,hPdiv,hR',hPmod,hr24,hp6,hRc,hPc] at hEntry
    simpa [he.ne',not_lt_of_ge hR,not_le.mpr hp3] using hEntry
  have hEnt:smallBEntry152 r p (10+12*l)=true:=(List.all_eq_true.mp hAll) _ (List.mem_range.mpr hl)
  rw[←hBE] at hEnt
  have hNear:nearEntry150 r p B=true:=by
    simpa only[smallBEntry152,if_neg (show ¬(r≤B∨p-r≤B∨4*B≤p-r) by omega)] using hEnt
  have hAeq:carrier150 r=(p*B)*q:=by
    change carrier152 r=(p*B)*q
    nlinarith only[hBM]
  have hDiv:carrier150 r/(p*B)=q:=by rw[hAeq,Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos hB)]
  have hMod:carrier150 r%(p*B)=0:=by rw[hAeq,Nat.mul_mod_right]
  simp [nearEntry150,hDiv,hMod,hq6,hQc,not_le.mpr hpq,not_le.mpr hLo,not_le.mpr hHi] at hNear

end Pair78

namespace Pair78

private def noRootPrimes152 : List ℕ :=
  [5,31,41,61,67,79,89,97,109,113,139,163,167,179,191,193]

private theorem no_root_table152 :
    noRootPrimes152.all (fun l=>(List.range l).all fun a=>decide (carrier152 a%l≠0))=true := by decide

private theorem carrier_expand152 (x:ℕ):
    carrier152 x+x^2=x^3+6*x+6 := by
  by_cases h:x=0
  · simp[h,carrier152]
  · have R:x^2*(x-1)+x^2=x^3:=by rw[←Nat.mul_succ,show (x-1).succ=x by omega,pow_succ] <;> ring
    dsimp[carrier152]
    nlinarith only[R]

/-- Every divisor of the carrier avoids the primes for which its cubic
has no root, independently of any bound on r or the quotient. -/
theorem carrier_avoid152 (r l:ℕ) (hl:l∈noRootPrimes152):¬l∣carrier152 r := by
  have hl0:0<l:=by
    simp [noRootPrimes152] at hl
    omega
  let a:=r%l
  have ha:a<l:=Nat.mod_lt _ hl0
  have hM:a≡r [MOD l]:=Nat.mod_modEq r l
  have hP:carrier152 a+a^2≡carrier152 r+r^2 [MOD l]:=by
    rw[carrier_expand152,carrier_expand152]
    exact ((hM.pow 3).add ((Nat.ModEq.refl 6).mul hM)).add (Nat.ModEq.refl 6)
  have hC:=Nat.ModEq.add_right_cancel (hM.pow 2) hP
  have hTab:=(List.all_eq_true.mp no_root_table152) l hl
  have h:= (List.all_eq_true.mp hTab) a (List.mem_range.mpr ha)
  have hA:carrier152 a%l≠0:=of_decide_eq_true h
  intro H
  have E:carrier152 r%l=0:=Nat.mod_eq_zero_of_dvd H
  change carrier152 a%l=carrier152 r%l at hC
  exact hA (hC.trans E)

theorem quotient_avoid152 {r p q B l:ℕ} (hBM:B*(p*q)=carrier152 r)
    (hl:l∈noRootPrimes152):¬l∣B := by
  intro H
  exact carrier_avoid152 r l hl (hBM ▸ dvd_mul_of_dvd_left H (p*q))

end Pair78

namespace Pair78

/-- Eliminate both inverses from the cofactor congruence. Since r²=1
modulo six, the unique cofactor residue is an explicit integer formula. -/
theorem cofactor_residue152 {r m B:ℕ} (hr:1<r) (hr6:r%6=5)
    (hD:r^2∣6*(r+1)^2*m+B^2):
    m ≡ ((5*r^2+1)/6)*((2*r-1)*B^2) [MOD r^2] := by
  let I:ℕ:=(5*r^2+1)/6
  have hZ:(r:ℤ)^2∣6*((r:ℤ)+1)^2*(m:ℤ)+(B:ℤ)^2:=by exact_mod_cast hD
  have hMul:(r:ℤ)^2∣(1-2*(r:ℤ))*(6*((r:ℤ)+1)^2*(m:ℤ)+(B:ℤ)^2):=
    dvd_mul_of_dvd_right hZ _
  have E:(1-2*(r:ℤ))*(6*((r:ℤ)+1)^2*(m:ℤ)+(B:ℤ)^2)=
      (6*(m:ℤ)+(1-2*(r:ℤ))*(B:ℤ)^2)+(r:ℤ)^2*(-6*(2*(r:ℤ)+3)*(m:ℤ)):=by ring
  rw[E] at hMul
  have hZ2:(r:ℤ)^2∣6*(m:ℤ)+(1-2*(r:ℤ))*(B:ℤ)^2:=by
    have H:=dvd_sub hMul (dvd_mul_right ((r:ℤ)^2) (-6*(2*(r:ℤ)+3)*(m:ℤ)))
    simpa only[add_sub_cancel_right] using H
  have hM:((2*r-1)*B^2) ≡ 6*m [MOD r^2]:=by
    apply Nat.modEq_iff_dvd.mpr
    push_cast [Nat.cast_sub (show 1≤2*r by omega)]
    have E:(6*(m:ℤ)-((2*(r:ℤ)-1)*(B:ℤ)^2))=6*(m:ℤ)+(1-2*(r:ℤ))*(B:ℤ)^2:=by ring
    rwa[E]
  have hr2:r^2%6=1:=by rw[Nat.pow_mod,hr6]
  have hInvD:6∣5*r^2+1:=by
    apply Nat.dvd_of_mod_eq_zero
    rw[Nat.add_mod,Nat.mul_mod,hr2]
  have hInv:6*I=5*r^2+1:=Nat.mul_div_cancel' hInvD
  have hM':I*((2*r-1)*B^2) ≡ I*(6*m) [MOD r^2]:=hM.mul_left I
  have hIE:I*(6*m)=(5*r^2+1)*m:=by
    nlinarith only[congrArg (fun x:ℕ=>x*m) hInv]
  rw[hIE] at hM'
  have hEnd:(5*r^2+1)*m ≡ m [MOD r^2]:=by
    apply Nat.modEq_iff_dvd.mpr
    push_cast
    refine ⟨-5*(m:ℤ),?_⟩
    ring
  exact (hM'.trans hEnd).symm

end Pair78

namespace Pair78

private theorem exp64_152 (j:ℕ):64*(4*(13+j)+2)<2^((13+j)-1) := by
  induction j with
  | zero=>norm_num
  | succ j ih=>
    have H:64*(4*(13+(j+1))+2)≤2*(64*(4*(13+j)+2)):=by omega
    have I:=Nat.mul_lt_mul_of_pos_left ih (by decide:0<2)
    have E:2^((13+(j+1))-1)=2*2^((13+j)-1):=by
      rw[show (13+(j+1))-1=((13+j)-1)+1 by omega,pow_succ']
    rw[E]
    exact H.trans_lt I

private theorem support64_152 {r k:ℕ} (hr:r.Prime) (hR:4096≤r)
    (hK:k<4*Nat.clog 2 r+2):64*k<r := by
  let L:=Nat.clog 2 r
  have hR':4096<r:=by
    by_contra! h
    have E:r=4096:=by omega
    rw[E] at hr
    norm_num at hr
  have hL:13≤L:=by
    have E:12 < Nat.clog 2 r:=(Nat.lt_clog_iff_pow_lt (by decide:1<2)).mpr (by norm_num <;> omega)
    omega
  have hPow:2^(L-1)<r:=Nat.pow_pred_clog_lt_self (by decide:1<2) (by omega)
  have h64:64*(4*L+2)<2^(L-1):=by
    let j:=L-13
    have E:L=13+j:=by dsimp[j];omega
    rw[E]
    exact exp64_152 j
  change k<4*L+2 at hK
  omega

/-- Keeping the repeated-prime defect in the normalized inequality
gives a strict all-size bound p/r<16/7, once r≥4096. -/
theorem sharp_p152 {r p q k:ℕ}
    (hR:4096≤r) (hp:0<p) (hq:p≤q) (hE:r*(p+q-1)≤p*q) (hK:64*k<r)
    (hDef:(p*q-r*(p+q-1))^2*(p*q)*r^3≤k*(r^2+64)*(p*q)^3):
    7*p<16*r := by
  let W:=p*q
  let E:=W-r*(p+q-1)
  have hW:0<W:=Nat.mul_pos hp (by omega)
  have hEq:E+r*(p+q-1)=W:=Nat.sub_add_cancel hE
  by_contra! H
  have H1:=Nat.mul_le_mul_right q H
  have H2:=Nat.mul_le_mul_right p (H.trans (Nat.mul_le_mul_left 7 hq))
  have hs: (p+q-1)+1=p+q:=Nat.sub_add_cancel (by omega)
  have hs':=congrArg (fun x:ℕ=>r*x) hs
  have hW8:W≤8*E:=by dsimp[W] at hEq ⊢; nlinarith only[H1,H2,hEq,hs']
  have hSq:=Nat.pow_le_pow_left hW8 2
  have H3:=Nat.mul_le_mul_right (W*r^3) hSq
  change E^2*W*r^3≤k*(r^2+64)*W^3 at hDef
  have H4:=Nat.mul_le_mul_left 64 hDef
  have H5:W^3*r^3≤W^3*(64*k*(r^2+64)):=by nlinarith only[H3,H4]
  have H6:=Nat.le_of_mul_le_mul_left H5 (pow_pos hW 3)
  have H7:=Nat.mul_le_mul_right (r^2+64) (show 64*k+1≤r by omega)
  have H8:r^2+64>64*r:=by
    have E:=Nat.mul_le_mul_right r (show 4096≤r by omega)
    nlinarith only[E]
  nlinarith only[H6,H7,H8]

end Pair78

namespace Pair78

/-- An exact quadratic inequality improves the general quotient bound
to B<r/4. The integral factor (p-2r)(p-2r+1) is always nonnegative. -/
theorem carrier_quarter152 {r p B:ℕ} (hr:4096≤r) (hp:r<p)
    (hLo:r*p*(p-1)*B < (p-r)*carrier152 r):
    4*B < r := by
  let x:ℤ:=(p:ℤ)-2*r
  have hx:0≤x*(x+1):=by
    by_cases h:0≤x
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hpZ:((4:ℤ)*r-2)*((p:ℤ)-r)≤(p:ℤ)*((p:ℤ)-1):=by
    dsimp[x] at hx
    nlinarith only[hx]
  have hP:(4*r-2)*(p-r)≤p*(p-1):=by
    zify [show 2≤4*r by omega,hp.le,show 1≤p by omega]
    exact hpZ
  have hA:4*carrier152 r < (4*r-2)*r^2:=by
    have H:r^2≥4096*r:=by
      have E:=Nat.mul_le_mul_right r hr
      nlinarith only[E]
    have R:r^2*(r-1)+r^2=r^3:=by rw[←Nat.mul_succ,show (r-1).succ=r by omega,pow_succ] <;> ring
    have X:(4*r-2)+2=4*r:=by omega
    have X':=(congrArg (fun x:ℕ=>x*r^2) X)
    rw[Nat.add_mul] at X'
    have hSmall:24*r+24<2*r^2:=by omega
    dsimp[carrier152]
    nlinarith only[R,X',hSmall]
  have hD:0<p-r:=by omega
  have h1:=Nat.mul_lt_mul_of_pos_right hA hD
  have h2:=Nat.mul_le_mul_left (r^2) hP
  have h3:=Nat.mul_lt_mul_of_pos_left hLo (by decide:0<4)
  have hFinal:(r*p*(p-1))*(4*B)<(r*p*(p-1))*r:=by nlinarith only[h1,h2,h3]
  exact Nat.lt_of_mul_lt_mul_left hFinal

end Pair78

namespace Pair78

private theorem gap_divisor152 {r p q B:ℕ} (hr:4096≤r) (hp:r<p)
    (hBM:B*(p*q)=carrier152 r):
    p∣(p-r)^3+(p-r)^2+6*(p-r)-6 := by
  let d:=p-r
  have hd:0<d:=by dsimp[d];omega
  have hP:r+d=p:=Nat.add_sub_of_le hp.le
  have hPZ:(r:ℤ)+(d:ℤ)=p:=by exact_mod_cast hP
  have hpD:p∣carrier152 r:=⟨B*q,by nlinarith only[hBM]⟩
  have hDZ:(p:ℤ)∣(r:ℤ)^2*((r:ℤ)-1)+6*r+6:=by
    dsimp[carrier152] at hpD
    zify [show 1≤r by omega] at hpD
    exact hpD
  have hSum:(p:ℤ)∣((r:ℤ)^2*((r:ℤ)-1)+6*r+6)+((d:ℤ)^3+(d:ℤ)^2+6*d-6):=by
    refine ⟨(r:ℤ)^2-(r:ℤ)*d+(d:ℤ)^2-r+d+6,?_⟩
    linear_combination ((r:ℤ)^2-(r:ℤ)*d+(d:ℤ)^2-r+d+6)*hPZ
  have hDiv:(p:ℤ)∣(d:ℤ)^3+(d:ℤ)^2+6*d-6:=by
    have H:=dvd_sub hSum hDZ
    simpa only[add_sub_cancel_left] using H
  have hSix:6≤d^3+d^2+6*d:=by omega
  have hDN:p∣d^3+d^2+6*d-6:=by
    have E:((d^3+d^2+6*d-6:ℕ):ℤ)=(d:ℤ)^3+(d:ℤ)^2+6*d-6:=by
      rw[Nat.cast_sub hSix]
      push_cast
      ring
    have H:(p:ℤ)∣((d^3+d^2+6*d-6:ℕ):ℤ):=by rw[E];exact hDiv
    exact_mod_cast H
  exact hDN

/-- The arithmetic witness is the surviving normalized close sector.
Earlier work on the separated sector and single repeats is independent.
The present split refines only witnesses satisfying these verified
carrier, support and defect restrictions. -/
private def CloseWitness152 (u r p q m B:ℕ):Prop :=
  p.Prime ∧ q.Prime ∧ r<p ∧ p<q ∧ p%6=5 ∧ q%6=5 ∧
  m≠0 ∧ p.Coprime m ∧ q.Coprime m ∧ u=p^2*q^2*m ∧
  (∀ t∈m.primeFactors,m.factorization t=1) ∧
  0<B ∧ B%12=10 ∧ B<r ∧ B<p-r ∧ p-r<19*B ∧ p<3*r ∧
  B*(p*q)=carrier152 r ∧ r*(p-1)<(p-r)*q ∧ (p-r)*q<2*r*(p-1) ∧
  r*p*(p-1)*B < (p-r)*carrier152 r ∧ (p-r)*carrier152 r < 2*r*p*(p-1)*B ∧
  r^2∣6*(r+1)^2*m+B^2 ∧
  m.primeFactors.card<4*Nat.clog 2 r+2 ∧
  (p*q-r*(p+q-1))^2*(p*q)*r^3 ≤ m.primeFactors.card*(r^2+64)*(p*q)^3

private def CloseSector152 (u r j d:ℕ):Prop :=
  j=1 ∧ d=1 ∧ 4096≤r ∧ r%24=11 ∧ ∃ p q m B:ℕ,CloseWitness152 u r p q m B

private def RefinedSector152 (u r j d:ℕ):Prop :=
  j=1 ∧ d=1 ∧ 4096≤r ∧ r%24=11 ∧ ∃ p q m B:ℕ,
    CloseWitness152 u r p q m B ∧ 250<B ∧ 4*B<r ∧ 7*p<16*r ∧
    (∀ l∈noRootPrimes152,¬l∣B) ∧
    m ≡ ((5*r^2+1)/6)*((2*r-1)*B^2) [MOD r^2]

theorem refine_close152 {u r j d:ℕ} (hr:r.Prime) (h:CloseSector152 u r j d):
    RefinedSector152 u r j d := by
  obtain ⟨hj,hd,hR,hr24,p,q,m,B,hW⟩:=h
  have hCopy:=hW
  obtain ⟨hp,hq,hrp,hpq,hp6,hq6,hm,hcp,hcq,hU,hE,hB,hB12,hBr,hBd,hGap,hP3,hBM,hLo,hNear,hL,hH,hMod,hK,hDef⟩:=hW
  have hD:=gap_divisor152 hR hrp hBM
  have hBbig:250<B:=by
    by_contra! h
    have hSmall:=small_gap152 hR hrp hB h hGap hH
    exact no_small_B152 hr hp hq hR hr24 hrp hpq hP3 hp6 hq6 hB h hB12 hBr hBd hD hSmall hBM hLo hNear
  have hQuarter:=carrier_quarter152 hR hrp hL
  have hE0:r*(p+q-1)≤p*q:=by
    have J:=hLo
    zify [hp.one_le,hrp.le] at J
    zify [show 1≤p+q by have:=hp.two_le;omega]
    nlinarith only[J]
  have hSharp:=sharp_p152 hR hp.pos hpq.le hE0 (support64_152 hr hR hK) hDef
  have hAvoid:∀l∈noRootPrimes152,¬l∣B:=fun l hl=>quotient_avoid152 hBM hl
  have hr6:r%6=5:=by omega
  have hExact:=cofactor_residue152 (by omega:1<r) hr6 hMod
  exact ⟨hj,hd,hR,hr24,p,q,m,B,hCopy,hBbig,hQuarter,hSharp,hAvoid,hExact⟩

end Pair78

namespace Pair78

private def sigmaCarrier154 (r:ℕ):ℕ:=r^4+r^3+3*r^2+6*r+6
private def beta154 (r p q:ℕ):ℕ:=r*(p-1)*(q-1)
private def gamma154 (r p q:ℕ):ℕ:=r^2*((p^2+p+1)*(q^2+q+1))

/-- The two normalized cofactor moments, in exact natural-number form. -/
theorem moments154 {u r s p q m B:ℕ} (hr:r.Prime) (hs:s.Prime) (hrs:r≠s)
    (hp:p.Prime) (hq:q.Prime) (hpq:p≠q)
    (hcp:p.Coprime m) (hcq:q.Coprime m)
    (hU:u=p^2*q^2*m) (hab:u+6=r^2*s)
    (hphi:(u+6).totient=u.totient+12) (hsig:σ 1 (u+6)=σ 1 u+4)
    (hBM:B*(p*q)=carrier152 r):
    (r-1)*(p*q)*m=beta154 r p q*m.totient+B ∧
    gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r := by
  let W:=p*q
  have hW:0<W:=Nat.mul_pos hp.pos hq.pos
  have hPQ:Nat.Coprime (p^2) (q^2):=(((Nat.coprime_primes hp hq).mpr hpq).pow_left 2).pow_right 2
  have hCM:Nat.Coprime (p^2*q^2) m:=Nat.Coprime.mul_left (hcp.pow_left _) (hcq.pow_left _)
  have hPh:u.totient=W*(p-1)*(q-1)*m.totient:=by
    rw[hU,Nat.totient_mul hCM,Nat.totient_mul hPQ,
      Nat.totient_prime_pow hp (by decide:0<2),Nat.totient_prime_pow hq (by decide:0<2)]
    dsimp[W];ring
  have hUW:u=W^2*m:=by rw[hU];dsimp[W];ring
  have hPhiN:u.totient+12=r*(r-1)*(s-1):=by
    rw[←hphi,hab,Nat.totient_mul (((Nat.coprime_primes hr hs).mpr hrs).pow_left _),
       Nat.totient_prime_pow hr (by decide:0<2),Nat.totient_prime hs,pow_one]
  have hUZ:(u:ℤ)+6=(r:ℤ)^2*s:=by exact_mod_cast hab
  have hPhi:(u.totient:ℤ)+12=(r:ℤ)*((r:ℤ)-1)*((s:ℤ)-1):=by
    zify[hr.one_le,hs.one_le] at hPhiN
    exact hPhiN
  have hId:r*u.totient+carrier152 r=(r-1)*u:=by
    have hUZ':(u:ℤ)=(r:ℤ)^2*s-6:=by omega
    have hPhi':(u.totient:ℤ)=(r:ℤ)*((r:ℤ)-1)*((s:ℤ)-1)-12:=by omega
    dsimp[carrier152]
    zify[hr.one_le]
    rw[hUZ',hPhi']
    ring
  have hEq:(r-1)*W*m=beta154 r p q*m.totient+B:=by
    rw[hPh,hUW,←hBM] at hId
    apply Nat.eq_of_mul_eq_mul_left hW
    unfold beta154
    change W*((r-1)*W*m)=W*(r*(p-1)*(q-1)*m.totient+B)
    change r*(W*(p-1)*(q-1)*m.totient)+B*W=(r-1)*(W^2*m) at hId
    nlinarith only[hId]
  have hS0 (t:ℕ)(ht:t.Prime):σ 1 (t^2)=t^2+t+1:=by
    rw[sigma_one_apply_prime_pow ht]
    norm_num[Finset.sum_range_succ,pow_succ]
    ring
  have hS1 (t:ℕ)(ht:t.Prime):σ 1 t=t+1:=by
    simpa[Finset.sum_range_succ,add_comm] using (sigma_one_apply_prime_pow (i:=1) ht)
  let G:=(p^2+p+1)*(q^2+q+1)
  have hSR:σ 1 u=G*σ 1 m:=by
    rw[hU,isMultiplicative_sigma.map_mul_of_coprime hCM,isMultiplicative_sigma.map_mul_of_coprime hPQ,hS0 p hp,hS0 q hq] <;> rfl
  have hSigN:σ 1 u+4=(r^2+r+1)*(s+1):=by
    rw[←hsig,hab,isMultiplicative_sigma.map_mul_of_coprime (((Nat.coprime_primes hr hs).mpr hrs).pow_left _),hS0 r hr,hS1 s hs]
  have hSig:(σ 1 u:ℤ)+4=((r:ℤ)^2+r+1)*((s:ℤ)+1):=by exact_mod_cast hSigN
  have hIdS:(r:ℤ)^2*(σ 1 u:ℤ)=((r:ℤ)^2+r+1)*u+((r:ℤ)^4+(r:ℤ)^3+3*(r:ℤ)^2+6*r+6):=by
    linear_combination (r:ℤ)^2*hSig-((r:ℤ)^2+r+1)*hUZ
  have hIdN:r^2*σ 1 u=(r^2+r+1)*u+sigmaCarrier154 r:=by
    unfold sigmaCarrier154
    exact_mod_cast hIdS
  have hEqS:gamma154 r p q*σ 1 m=(r^2+r+1)*W^2*m+sigmaCarrier154 r:=by
    rw[hSR,hUW] at hIdN
    unfold gamma154
    change r^2*G*σ 1 m=(r^2+r+1)*W^2*m+sigmaCarrier154 r
    nlinarith only[hIdN]
  exact ⟨hEq,hEqS⟩

/-- An exact divisibility test on every divisor of the radical times
the cofactor, not just on the two repeated primes. -/
theorem phi_divisor154 {r p q m B l:ℕ}
    (hEq:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hl:l∣(p*q)*m):
    l∣beta154 r p q*m.totient ↔ l∣B := by
  have L:l∣beta154 r p q*m.totient+B:=by
    rw[←hEq,mul_assoc]
    exact dvd_mul_of_dvd_right hl _
  constructor
  · intro h
    have E:=Nat.dvd_sub L h
    simpa using E
  · intro h
    have E:=Nat.dvd_sub L h
    simpa using E

/-- The corresponding exact test for the divisor sum moment. -/
theorem sigma_divisor154 {r p q m l:ℕ}
    (hEq:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r)
    (hl:l∣(p*q)^2*m):
    l∣gamma154 r p q*σ 1 m ↔ l∣sigmaCarrier154 r := by
  have L:l∣(r^2+r+1)*(p*q)^2*m:=by
    rw[mul_assoc]
    exact dvd_mul_of_dvd_right hl _
  rw[hEq]
  exact (Nat.dvd_add_iff_right L).symm

/-- A small integral Bezout identity for the two carrier polynomials.
In particular no prime exceeding 348 divides both. -/
theorem carrier_bezout154 {r l:ℕ} (hr:1≤r)
    (ha:l∣carrier152 r) (hc:l∣sigmaCarrier154 r):l∣348 := by
  have haZ:((l:ℤ)∣(r:ℤ)^2*((r:ℤ)-1)+6*r+6):=by
    unfold carrier152 at ha
    zify[hr] at ha
    exact ha
  have hcZ:((l:ℤ)∣(r:ℤ)^4+(r:ℤ)^3+3*(r:ℤ)^2+6*r+6):=by
    unfold sigmaCarrier154 at hc
    exact_mod_cast hc
  obtain ⟨a,haZ⟩:=haZ
  obtain ⟨c,hcZ⟩:=hcZ
  have E:(348:ℤ)=((13:ℤ)*r^2-20*r+91)*((r:ℤ)^4+(r:ℤ)^3+3*(r:ℤ)^2+6*r+6)-
       ((13:ℤ)*r^3+6*r^2+38*r+33)*((r:ℤ)^2*((r:ℤ)-1)+6*r+6):=by ring
  rw[haZ,hcZ] at E
  have D:(l:ℤ)∣(348:ℤ):=⟨((13:ℤ)*r^2-20*r+91)*c-
      ((13:ℤ)*r^3+6*r^2+38*r+33)*a, by rw[E];ring⟩
  exact_mod_cast D

private theorem sigmaCarrier_odd154 {r:ℕ} (hr:r%2=1):
    sigmaCarrier154 r%2=1 := by
  have hM:r≡1 [MOD 2]:=by change r%2=1%2;omega
  have H:sigmaCarrier154 r ≡ sigmaCarrier154 1 [MOD 2]:=by
    unfold sigmaCarrier154
    exact ((((hM.pow 4).add (hM.pow 3)).add ((Nat.ModEq.refl 3).mul (hM.pow 2))).add
      ((Nat.ModEq.refl 6).mul hM)).add (Nat.ModEq.refl 6)
  change sigmaCarrier154 r%2=sigmaCarrier154 1%2 at H
  exact H.trans (by decide)

/-- The only possible common prime in the exact carrier constraints is 29.
The factors of 2 and 3 of the Bezout constant are excluded by parity. -/
theorem carrier_common29_154 {r B l:ℕ} (hr:1≤r) (hr2:r%2=1)
    (hB12:B%12=10) (hBA:B∣carrier152 r)
    (hB:l∣B) (hC:l∣sigmaCarrier154 r):l∣29 := by
  have D:=carrier_bezout154 hr (dvd_trans hB hBA) hC
  have h2:¬2∣l:=by
    intro H
    have F:=Nat.mod_eq_zero_of_dvd (dvd_trans H hC)
    have G:=sigmaCarrier_odd154 hr2
    omega
  have h3:¬3∣l:=by
    intro H
    have F:=Nat.mod_eq_zero_of_dvd (dvd_trans H hB)
    omega
  have c2:Nat.Coprime l 2:=((Nat.prime_two.coprime_iff_not_dvd).mpr h2).symm
  have c3:Nat.Coprime l 3:=((Nat.prime_three.coprime_iff_not_dvd).mpr h3).symm
  have c12:Nat.Coprime l 12:=by
    have E:=Nat.Coprime.mul_right (c2.pow_right 2) c3
    norm_num at E
    exact E
  have D':l∣12*29:=by simpa using D
  exact c12.dvd_of_dvd_mul_left D'

/-- The repeated primes cannot occur in either cofactor moment. Consequently
each is coprime to every simple prime shifted by either sign. -/
theorem repeated_coprime154 {r p q m B:ℕ} (hr:4096≤r) (hp:p.Prime) (hq:q.Prime)
    (hrp:r<p) (hpq:p<q) (hB:0<B) (hBr:B<r)
    (hBM:B*(p*q)=carrier152 r)
    (hP:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hS:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r):
    Nat.Coprime (p*q) (beta154 r p q*m.totient) ∧
    Nat.Coprime ((p*q)^2) (gamma154 r p q*σ 1 m) := by
  have Wd (l:ℕ)(hl:l∣p*q):l∣(p*q)*m:=dvd_mul_of_dvd_left hl _
  have Wd2 (l:ℕ)(hl:l∣p*q):l∣(p*q)^2*m:=dvd_mul_of_dvd_left
    (by rw[pow_two];exact dvd_mul_of_dvd_left hl _) _
  have Ad (l:ℕ)(hl:l∣p*q):l∣carrier152 r:=by rw[←hBM];exact dvd_mul_of_dvd_right hl _
  have pD:p∣p*q:=dvd_mul_right _ _
  have qD:q∣p*q:=dvd_mul_left _ _
  have cp {l:ℕ} (hl:l.Prime) (hL:r<l) (hd:l∣p*q):
      l.Coprime (beta154 r p q*m.totient):=by
    apply hl.coprime_iff_not_dvd.mpr
    intro H
    have D: l∣B :=(phi_divisor154 hP (Wd l hd)).mp H
    have :=Nat.le_of_dvd hB D
    omega
  have cs {l:ℕ} (hl:l.Prime) (hL:r<l) (hd:l∣p*q):
      l.Coprime (gamma154 r p q*σ 1 m):=by
    apply hl.coprime_iff_not_dvd.mpr
    intro H
    have D:l∣sigmaCarrier154 r:=(sigma_divisor154 hS (Wd2 l hd)).mp H
    have E:=carrier_bezout154 (by omega:1≤r) (Ad l hd) D
    have :=Nat.le_of_dvd (by decide:0<348) E
    omega
  exact ⟨Nat.Coprime.mul_left (cp hp hrp pD) (cp hq (by omega) qD),
    (Nat.Coprime.mul_left (cs hp hrp pD) (cs hq (by omega) qD)).pow_left 2⟩

/-- Exact residue classes of both moments modulo the repeated-prime
carrier, with invertible coefficients. -/
theorem moment_residues154 {r p q m B:ℕ}
    (hP:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hS:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r)
    (hCP:Nat.Coprime (p*q) (beta154 r p q*m.totient))
    (hCS:Nat.Coprime ((p*q)^2) (gamma154 r p q*σ 1 m)):
    (beta154 r p q*m.totient+B ≡ 0 [MOD p*q]) ∧
    (gamma154 r p q*σ 1 m ≡ sigmaCarrier154 r [MOD (p*q)^2]) ∧
    (∀ x:ℕ,beta154 r p q*x+B ≡ 0 [MOD p*q]→ x ≡ m.totient [MOD p*q]) ∧
    (∀ x:ℕ,gamma154 r p q*x ≡ sigmaCarrier154 r [MOD (p*q)^2]→ x ≡ σ 1 m [MOD (p*q)^2]) := by
  have P:beta154 r p q*m.totient+B ≡ 0 [MOD p*q]:=by
    rw[Nat.modEq_zero_iff_dvd,←hP,mul_assoc]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have S:gamma154 r p q*σ 1 m ≡ sigmaCarrier154 r [MOD (p*q)^2]:=by
    rw[hS]
    have D:((r^2+r+1)*(p*q)^2*m) ≡ 0 [MOD (p*q)^2]:=by
      rw[Nat.modEq_zero_iff_dvd]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    simpa using D.add (Nat.ModEq.refl (sigmaCarrier154 r))
  have C1:Nat.Coprime (p*q) (beta154 r p q):=hCP.coprime_dvd_right (dvd_mul_right _ _)
  have C2:Nat.Coprime ((p*q)^2) (gamma154 r p q):=hCS.coprime_dvd_right (dvd_mul_right _ _)
  refine ⟨P,S,?_,?_⟩
  · intro x hx
    have E:=hx.trans P.symm
    exact Nat.ModEq.cancel_left_of_coprime C1 (Nat.ModEq.add_right_cancel (Nat.ModEq.refl B) E)
  · intro x hx
    exact Nat.ModEq.cancel_left_of_coprime C2 (hx.trans S.symm)

end Pair78

namespace Pair78

private theorem squarefree_moments154 {m:ℕ} (hm:m≠0)
    (he:∀ t∈m.primeFactors,m.factorization t=1):
    m.totient=(∏ t∈m.primeFactors,(t-1)) ∧
    σ 1 m=(∏ t∈m.primeFactors,(t+1)) := by
  constructor
  · rw[Nat.totient_eq_prod_factorization hm,Nat.prod_factorization_eq_prod_primeFactors]
    refine Finset.prod_congr rfl ?_
    intro t ht
    rw[he t ht];simp
  · rw[sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm]
    refine Finset.prod_congr rfl ?_
    intro t ht
    rw[he t ht]
    simp[Finset.sum_range_succ,add_comm]

/-- Every simple prime avoids both residue signs modulo either repeated
prime. Also, a simple prime above B cannot divide another simple prime
minus one; plus-one divisibility forces the sigma carrier. -/
theorem support_edges154 {r p q m B:ℕ} (hm:m≠0)
    (he:∀ t∈m.primeFactors,m.factorization t=1)
    (hB:0<B)
    (hP:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hS:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r)
    (hCP:Nat.Coprime (p*q) (beta154 r p q*m.totient))
    (hCS:Nat.Coprime ((p*q)^2) (gamma154 r p q*σ 1 m)):
    (∀ t∈m.primeFactors,Nat.Coprime (p*q) (t-1) ∧ Nat.Coprime (p*q) (t+1)) ∧
    (∀ t∈m.primeFactors,B<t→Nat.Coprime t (beta154 r p q) ∧ Nat.Coprime t m.totient) ∧
    (∀ t∈m.primeFactors,∀ v∈m.primeFactors,t∣v-1→t∣B) ∧
    (∀ t∈m.primeFactors,∀ v∈m.primeFactors,t∣v+1→t∣sigmaCarrier154 r) := by
  obtain ⟨hPhi,hSig⟩:=squarefree_moments154 hm he
  have P (t:ℕ)(ht:t∈m.primeFactors):t-1∣m.totient:=by
    rw[hPhi]
    exact Finset.dvd_prod_of_mem _ ht
  have S (t:ℕ)(ht:t∈m.primeFactors):t+1∣σ 1 m:=by
    rw[hSig]
    exact Finset.dvd_prod_of_mem _ ht
  have Wd (t:ℕ)(ht:t∈m.primeFactors):t∣(p*q)*m:=
    dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors ht) _
  have Wd2 (t:ℕ)(ht:t∈m.primeFactors):t∣(p*q)^2*m:=
    dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors ht) _
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    have D1:t-1∣beta154 r p q*m.totient:=dvd_mul_of_dvd_right (P t ht) _
    have D2:t+1∣gamma154 r p q*σ 1 m:=dvd_mul_of_dvd_right (S t ht) _
    have C2:=hCS.coprime_dvd_left (show p*q∣(p*q)^2 by rw[pow_two];exact dvd_mul_right _ _)
    exact ⟨hCP.coprime_dvd_right D1,C2.coprime_dvd_right D2⟩
  · intro t ht hT
    have hp:=Nat.prime_of_mem_primeFactors ht
    have C:t.Coprime (beta154 r p q*m.totient):=by
      apply hp.coprime_iff_not_dvd.mpr
      intro H
      have D: t∣B :=(phi_divisor154 hP (Wd t ht)).mp H
      have :=Nat.le_of_dvd hB D
      omega
    exact ⟨C.coprime_dvd_right (dvd_mul_right _ _),C.coprime_dvd_right (dvd_mul_left _ _)⟩
  · intro t ht v hv H
    exact (phi_divisor154 hP (Wd t ht)).mp (dvd_mul_of_dvd_right (dvd_trans H (P v hv)) _)
  · intro t ht v hv H
    exact (sigma_divisor154 hS (Wd2 t ht)).mp (dvd_mul_of_dvd_right (dvd_trans H (S v hv)) _)

/-- Any common divisor shared by the lower product and both reduced
moments divides 29. This combines the exact phi and sigma constraints
without a primality assumption on the divisor. -/
theorem common_moment29_154 {r p q m B l:ℕ} (hr:1≤r) (hr2:r%2=1)
    (hB12:B%12=10) (hBM:B*(p*q)=carrier152 r)
    (hP:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hS:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r)
    (hl:l∣(p*q)*m) (hlP:l∣beta154 r p q*m.totient)
    (hlS:l∣gamma154 r p q*σ 1 m):l∣29 := by
  have hB:l∣B:=(phi_divisor154 hP hl).mp hlP
  have hl':l∣(p*q)^2*m:=by
    rw[pow_two,mul_assoc]
    exact dvd_mul_of_dvd_right hl _
  have hC:l∣sigmaCarrier154 r:=(sigma_divisor154 hS hl').mp hlS
  have hBA:B∣carrier152 r:=⟨p*q,hBM.symm⟩
  exact carrier_common29_154 hr hr2 hB12 hBA hB hC

end Pair78

namespace Pair78

/-- The gap bound is asymptotically stronger than any fixed p/r bound
above two: if p≥2r its excess is O(sqrt(r log r)). -/
theorem asymptotic_p154 {r p q k:ℕ} (hR:4096≤r) (hp:0<p) (hq:p≤q)
    (hE:r*(p+q-1)≤p*q) (hP:7*p<16*r)
    (hDef:(p*q-r*(p+q-1))^2*(p*q)*r^3≤k*(r^2+64)*(p*q)^3):
    (p-2*r)^2≤6*k*r := by
  by_cases hp2:p≤2*r
  · simp[Nat.sub_eq_zero_of_le hp2]
  let W:=p*q
  let E:=W-r*(p+q-1)
  let d:=p-2*r
  have hq0:0<q:=by omega
  have hW:0<W:=Nat.mul_pos hp hq0
  have hEq:E+r*(p+q-1)=W:=Nat.sub_add_cancel hE
  have hD:d+2*r=p:=Nat.sub_add_cancel (by omega)
  have hQ:r*p≤r*q:=Nat.mul_le_mul_left r hq
  have hs:(p+q-1)+1=p+q:=Nat.sub_add_cancel (by omega)
  have hDQ:d*q≤E:=by
    dsimp[W] at hEq
    nlinarith only[hEq,hQ,congrArg (fun x:ℕ=>x*q) hD,congrArg (fun x:ℕ=>r*x) hs]
  have hDS:=Nat.pow_le_pow_left hDQ 2
  have hL:=Nat.mul_le_mul_right (W*r^3) hDS
  change E^2*W*r^3≤k*(r^2+64)*W^3 at hDef
  have hL':(q^2*W)*(d^2*r^3)≤(q^2*W)*(k*(r^2+64)*p^2):=by
    dsimp[W] at hL hDef ⊢
    nlinarith only[hL,hDef]
  have hL'':d^2*r^3≤k*(r^2+64)*p^2:=Nat.le_of_mul_le_mul_left hL' (Nat.mul_pos (pow_pos hq0 _) hW)
  have hP2:49*p^2≤256*r^2:=by
    have H:=Nat.pow_le_pow_left hP.le 2
    nlinarith only[H]
  have hZ:256*(r^2+64)≤294*r^2:=by
    have H:4096*r≤r^2:=by
      have I:=Nat.mul_le_mul_right r hR
      nlinarith only[I]
    omega
  have I1:=Nat.mul_le_mul_left 49 hL''
  have I2:=Nat.mul_le_mul_left (k*(r^2+64)) hP2
  have I3:=Nat.mul_le_mul_right (k*r^2) hZ
  have hFinal:(49*r^3)*d^2≤(49*r^3)*(6*k*r):=by nlinarith only[I1,I2,I3]
  exact Nat.le_of_mul_le_mul_left hFinal (Nat.mul_pos (by decide) (pow_pos (by omega) _))

/-- The quotient cannot approach r/4 too closely. Its positive deficit a
is congruent to r modulo B, hence B divides the very same carrier at a.
This gives a global cubic bound on r for each fixed deficit a. -/
theorem near_max_deficit154 {r p q B:ℕ} (hB:0<B) (hQuarter:4*B<r)
    (hBM:B*(p*q)=carrier152 r) (hr24:r%24=11) (hB12:B%12=10):
    let a:=r-4*B
    a%24=19 ∧ 19≤a ∧ B∣carrier152 a ∧
    B≤carrier152 a ∧ r≤4*a^3+24*a+24+a := by
  let a:=r-4*B
  have hA:a+4*B=r:=Nat.sub_add_cancel (by omega)
  have ha:a%24=19:=by dsimp[a];omega
  have hM:a≡r [MOD B]:=by
    rw[←hA]
    change a%B=(a+4*B)%B
    simp
  have hP:carrier152 a+a^2 ≡ carrier152 r+r^2 [MOD B]:=by
    rw[carrier_expand152,carrier_expand152]
    exact ((hM.pow 3).add ((Nat.ModEq.refl 6).mul hM)).add (Nat.ModEq.refl 6)
  have hC:=Nat.ModEq.add_right_cancel (hM.pow 2) hP
  have hDiv:B∣carrier152 r:=⟨p*q,hBM.symm⟩
  have hAdiv:B∣carrier152 a:=by
    apply Nat.dvd_of_mod_eq_zero
    change carrier152 a%B=carrier152 r%B at hC
    exact hC.trans (Nat.mod_eq_zero_of_dvd hDiv)
  have hCpos:0<carrier152 a:=by unfold carrier152;omega
  have hAlo:=Nat.le_of_dvd hCpos hAdiv
  have hExpand:=carrier_expand152 a
  refine ⟨ha,by omega,hAdiv,hAlo,?_⟩
  change r≤4*a^3+24*a+24+a
  omega

/-- The cubic carrier also excludes a thin integral strip around 2r:
if p=2r+e, p divides the fixed cubic in the excess e. -/
theorem doubled_gap154 {r p q B:ℕ} (hR:1≤r)
    (hBM:B*(p*q)=carrier152 r):
    (p:ℤ)∣((p:ℤ)-2*r)^3+2*((p:ℤ)-2*r)^2+24*((p:ℤ)-2*r)-48 := by
  let e:ℤ:=(p:ℤ)-2*r
  have hA:p∣carrier152 r:=⟨B*q,by nlinarith only[hBM]⟩
  have hAZ:(p:ℤ)∣(r:ℤ)^2*((r:ℤ)-1)+6*r+6:=by
    unfold carrier152 at hA
    zify[hR] at hA
    exact hA
  obtain ⟨c,hC⟩:=hAZ
  have hPoly:e^3+2*e^2+24*e-48+8*((r:ℤ)^2*((r:ℤ)-1)+6*r+6)=
       (p:ℤ)*((p:ℤ)^2-6*p*r+12*r^2+2*p-8*r+24):=by dsimp[e];ring
  have hE:e^3+2*e^2+24*e-48=(p:ℤ)*
      ((p:ℤ)^2-6*p*r+12*r^2+2*p-8*r+24-8*c):=by
    rw[hC] at hPoly
    linear_combination hPoly
  exact ⟨_,hE⟩

end Pair78

namespace Pair78

private def doublePoly154 (e:ℤ):ℤ:=e^3+2*e^2+24*e-48

private theorem doublePoly_nonzero154 (e:ℤ):doublePoly154 e≠0 := by
  unfold doublePoly154
  by_cases h:e≥2
  · have E:0≤(e-2)*(e+2):=mul_nonneg (by omega) (by omega)
    have E2:0≤(e-2)*(e^2+2*e+4):=mul_nonneg (by omega) (by nlinarith [sq_nonneg e])
    nlinarith only[E,E2,h]
  · by_cases h':e≤ -2
    · have E:e^2*(e+2)≤0:=mul_nonpos_of_nonneg_of_nonpos (sq_nonneg e) (by omega)
      nlinarith only[E,h']
    · interval_cases e <;> norm_num

/-- An effective lower bound on the signed excess |p-2r|, complementary
to the asymptotic upper bound on the positive excess. -/
theorem signed_gap_bound154 {r p q B:ℕ} (hR:4096≤r) (hp:r<p)
    (hBM:B*(p*q)=carrier152 r):
    let a:=((p:ℤ)-2*r).natAbs
    15≤a ∧ p≤a^3+2*a^2+24*a+48 := by
  let e:ℤ:=(p:ℤ)-2*r
  let a:=e.natAbs
  have H:(p:ℤ)∣doublePoly154 e:=doubled_gap154 (by omega:1≤r) hBM
  have D:p∣(doublePoly154 e).natAbs:=by
    simpa using Int.natAbs_dvd_natAbs.mpr H
  have hL:=Nat.le_of_dvd (Int.natAbs_pos.mpr (doublePoly_nonzero154 e)) D
  have h1:=Int.natAbs_add_le (e^3) (2*e^2)
  have h2:=Int.natAbs_add_le (e^3+2*e^2) (24*e)
  have h3:=Int.natAbs_sub_le (e^3+2*e^2+24*e) (48:ℤ)
  simp only[Int.natAbs_pow,Int.natAbs_mul] at h1 h2
  norm_num at h1 h2 h3
  have C:p≤a^3+2*a^2+24*a+48:=by
    unfold doublePoly154 at hL
    dsimp[a]
    omega
  refine ⟨?_,C⟩
  by_contra! h
  have h2':a^2≤14^2:=Nat.pow_le_pow_left (by omega) _
  have h3':a^3≤14^3:=Nat.pow_le_pow_left (by omega) _
  norm_num at h2' h3'
  omega

private theorem simultaneous_root29_154 :
    ∀ a:Fin 29, carrier152 a.val%29=0→sigmaCarrier154 a.val%29=0→a.val=24 := by decide

/-- If the exceptional shared carrier prime 29 occurs, the upper base
has a single possible residue modulo 29. -/
theorem common_root29_154 {r:ℕ} (hA:29∣carrier152 r) (hC:29∣sigmaCarrier154 r):
    r%29=24 := by
  let a:=r%29
  have ha:a<29:=Nat.mod_lt _ (by decide)
  have hM:a≡r [MOD 29]:=Nat.mod_modEq r 29
  have hP:carrier152 a+a^2 ≡ carrier152 r+r^2 [MOD 29]:=by
    rw[carrier_expand152,carrier_expand152]
    exact ((hM.pow 3).add ((Nat.ModEq.refl 6).mul hM)).add (Nat.ModEq.refl 6)
  have hAC:=Nat.ModEq.add_right_cancel (hM.pow 2) hP
  change carrier152 a%29=carrier152 r%29 at hAC
  have A:carrier152 a%29=0:=hAC.trans (Nat.mod_eq_zero_of_dvd hA)
  have hSC:sigmaCarrier154 a ≡ sigmaCarrier154 r [MOD 29]:=by
    unfold sigmaCarrier154
    exact ((((hM.pow 4).add (hM.pow 3)).add ((Nat.ModEq.refl 3).mul (hM.pow 2))).add
      ((Nat.ModEq.refl 6).mul hM)).add (Nat.ModEq.refl 6)
  change sigmaCarrier154 a%29=sigmaCarrier154 r%29 at hSC
  have C:sigmaCarrier154 a%29=0:=hSC.trans (Nat.mod_eq_zero_of_dvd hC)
  exact simultaneous_root29_154 ⟨a,ha⟩ A C

end Pair78

namespace Pair78

private def alpha154 (p q:ℕ):ℕ:=(p*q)*(p-1)*(q-1)

/-- The upper prime yields a further independent cofactor-totient residue.
Together with the repeated-prime residue it determines phi(m) uniquely
modulo r*p*q. -/
theorem cofactor_phi_crt154 {u r s p q m B:ℕ}
    (hR:4096≤r) (hr:r.Prime) (hs:s.Prime) (hrs:r≠s)
    (hp:p.Prime) (hq:q.Prime) (hpq:p≠q)
    (hrp:r<p) (hrq:r<q) (hcp:p.Coprime m) (hcq:q.Coprime m)
    (hU:u=p^2*q^2*m) (hab:u+6=r^2*s)
    (hphi:(u+6).totient=u.totient+12)
    (hUnique:∀ x:ℕ,beta154 r p q*x+B≡0 [MOD p*q]→x≡m.totient [MOD p*q]):
    r.Coprime m ∧ r.Coprime (alpha154 p q*m.totient) ∧
    (alpha154 p q*m.totient+12≡0 [MOD r]) ∧
    (∀ x:ℕ,alpha154 p q*x+12≡0 [MOD r]→
      beta154 r p q*x+B≡0 [MOD p*q]→
      x≡m.totient [MOD r*(p*q)]) := by
  let W:=p*q
  have hPQ:Nat.Coprime (p^2) (q^2):=(((Nat.coprime_primes hp hq).mpr hpq).pow_left 2).pow_right 2
  have hCM:Nat.Coprime (p^2*q^2) m:=Nat.Coprime.mul_left (hcp.pow_left _) (hcq.pow_left _)
  have hPh:u.totient=alpha154 p q*m.totient:=by
    rw[hU,Nat.totient_mul hCM,Nat.totient_mul hPQ,
      Nat.totient_prime_pow hp (by decide:0<2),Nat.totient_prime_pow hq (by decide:0<2)]
    unfold alpha154
    ring
  have hPhiN:u.totient+12=r*(r-1)*(s-1):=by
    rw[←hphi,hab,Nat.totient_mul (((Nat.coprime_primes hr hs).mpr hrs).pow_left _),
       Nat.totient_prime_pow hr (by decide:0<2),Nat.totient_prime hs,pow_one]
  have hrPh:r.Coprime (alpha154 p q*m.totient):=by
    apply hr.coprime_iff_not_dvd.mpr
    intro H
    have D:r∣u.totient+12:=by rw[hPhiN];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    rw[hPh] at D
    have E:=Nat.dvd_sub D H
    have F:r∣12:=by simpa using E
    have :=Nat.le_of_dvd (by decide:0<12) F
    omega
  have hrM:r.Coprime m:=by
    apply hr.coprime_iff_not_dvd.mpr
    intro H
    have M:r∣u:=by rw[hU];exact dvd_mul_of_dvd_right H _
    have N:r∣u+6:=by rw[hab,pow_two,mul_assoc];exact dvd_mul_right _ _
    have E:=Nat.dvd_sub N M
    have D:r∣6:=by simpa using E
    have :=Nat.le_of_dvd (by decide:0<6) D
    omega
  have P:alpha154 p q*m.totient+12≡0 [MOD r]:=by
    rw[←hPh,hPhiN,Nat.modEq_zero_iff_dvd]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hrA:r.Coprime (alpha154 p q):=hrPh.coprime_dvd_right (dvd_mul_right _ _)
  have hrW:r.Coprime (p*q):=Nat.Coprime.mul_right
    ((Nat.coprime_primes hr hp).mpr hrp.ne)
    ((Nat.coprime_primes hr hq).mpr hrq.ne)
  refine ⟨hrM,hrPh,P,?_⟩
  intro x hxR hxW
  have eR:x≡m.totient [MOD r]:=
    Nat.ModEq.cancel_left_of_coprime hrA
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 12) (hxR.trans P.symm))
  exact (Nat.modEq_and_modEq_iff_modEq_mul hrW).mp ⟨eR,hUnique x hxW⟩

end Pair78

namespace Pair78

private def MomentConstraints154 (r p q m B:ℕ):Prop :=
  (r-1)*(p*q)*m=beta154 r p q*m.totient+B ∧
  gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r ∧
  Nat.Coprime (p*q) (beta154 r p q*m.totient) ∧
  Nat.Coprime ((p*q)^2) (gamma154 r p q*σ 1 m) ∧
  (∀ l:ℕ,l∣(p*q)*m → (l∣beta154 r p q*m.totient ↔ l∣B)) ∧
  (∀ l:ℕ,l∣(p*q)^2*m → (l∣gamma154 r p q*σ 1 m ↔ l∣sigmaCarrier154 r)) ∧
  (∀ l:ℕ,l∣B → l∣sigmaCarrier154 r → l∣29) ∧
  (29∣B → 29∣sigmaCarrier154 r → r%29=24) ∧
  (∀ l:ℕ,l∣(p*q)*m → l∣beta154 r p q*m.totient → l∣gamma154 r p q*σ 1 m → l∣29) ∧
  (beta154 r p q*m.totient+B ≡ 0 [MOD p*q]) ∧
  (gamma154 r p q*σ 1 m ≡ sigmaCarrier154 r [MOD (p*q)^2]) ∧
  (∀ x:ℕ,beta154 r p q*x+B ≡ 0 [MOD p*q] → x ≡ m.totient [MOD p*q]) ∧
  (∀ x:ℕ,gamma154 r p q*x ≡ sigmaCarrier154 r [MOD (p*q)^2] → x ≡ σ 1 m [MOD (p*q)^2]) ∧
  (∀ t∈m.primeFactors,Nat.Coprime (p*q) (t-1) ∧ Nat.Coprime (p*q) (t+1)) ∧
  (∀ t∈m.primeFactors,B<t → Nat.Coprime t (beta154 r p q) ∧ Nat.Coprime t m.totient) ∧
  (∀ t∈m.primeFactors,∀ v∈m.primeFactors,t∣v-1 → t∣B) ∧
  (∀ t∈m.primeFactors,∀ v∈m.primeFactors,t∣v+1 → t∣sigmaCarrier154 r) ∧
  r.Coprime m ∧ r.Coprime (alpha154 p q*m.totient) ∧
  (alpha154 p q*m.totient+12≡0 [MOD r]) ∧
  (∀ x:ℕ,alpha154 p q*x+12≡0 [MOD r] → 
    beta154 r p q*x+B≡0 [MOD p*q] → x≡m.totient [MOD r*(p*q)])

private def GapConstraints154 (r p m B:ℕ):Prop :=
  p-r<11*B ∧ (p-2*r)^2 ≤ 6*m.primeFactors.card*r ∧
  (let a:=r-4*B; a%24=19 ∧ 19 ≤ a ∧ B∣carrier152 a ∧ B ≤ carrier152 a ∧ r ≤ 4*a^3+24*a+24+a) ∧
  ((p:ℤ)∣doublePoly154 ((p:ℤ)-2*r)) ∧
  (let a:=((p:ℤ)-2*r).natAbs; 15 ≤ a ∧ p ≤ a^3+2*a^2+24*a+48)

private def RefinedSector154 (u r j d:ℕ):Prop :=
  j=1 ∧ d=1 ∧ 4096 ≤ r ∧ r%24=11 ∧ ∃ p q m B:ℕ,
    CloseWitness152 u r p q m B ∧ 250<B ∧ 4*B<r ∧ 7*p<16*r ∧
    (∀ l∈noRootPrimes152,¬l∣B) ∧
    m ≡ ((5*r^2+1)/6)*((2*r-1)*B^2) [MOD r^2] ∧
    MomentConstraints154 r p q m B ∧ GapConstraints154 r p m B

theorem refine_close154 {u r s j d:ℕ}
    (hr:r.Prime) (hs:s.Prime) (hrs:r≠s)
    (hab:u+6=r^(2*j)*s^d) (hphi:(u+6).totient=u.totient+12)
    (hsig:σ 1 (u+6)=σ 1 u+4) (h:CloseSector152 u r j d):
    RefinedSector154 u r j d := by
  obtain ⟨hj,hd,hR,hr24,p,q,m,B,hW,hBig,hQuarter,hSharp,hAvoid,hExact⟩:=refine_close152 hr h
  have hCopy:=hW
  obtain ⟨hp,hq,hrp,hpq,hp6,hq6,hm,hcp,hcq,hU,hE,hB,hB12,hBr,hBd,hGap,hP3,hBM,hLo,hNear,hL,hH,hMod,hK,hDef⟩:=hW
  have hAB:u+6=r^2*s:=by simpa[hj,hd] using hab
  obtain ⟨hP,hS⟩:=moments154 hr hs hrs hp hq hpq.ne hcp hcq hU hAB hphi hsig hBM
  obtain ⟨hCP,hCS⟩:=repeated_coprime154 hR hp hq hrp hpq hB hBr hBM hP hS
  have hBA:B∣carrier152 r:=⟨p*q,hBM.symm⟩
  have hr2:r%2=1:=by omega
  have hCommon:∀ l:ℕ,l∣B → l∣sigmaCarrier154 r → l∣29:=fun l hlB hlC=>
    carrier_common29_154 (by omega:1 ≤ r) hr2 hB12 hBA hlB hlC
  have hRoot:29∣B → 29∣sigmaCarrier154 r → r%29=24:=fun hb hc=>
    common_root29_154 (dvd_trans hb hBA) hc
  have hCG:∀ l:ℕ,l∣(p*q)*m → l∣beta154 r p q*m.totient → l∣gamma154 r p q*σ 1 m → l∣29:=
    fun l hl hP' hS'=>common_moment29_154 (by omega:1 ≤ r) hr2 hB12 hBM hP hS hl hP' hS'
  obtain ⟨hPR,hSR,hPU,hSU⟩:=moment_residues154 hP hS hCP hCS
  obtain ⟨hEdges,hEdges2,hEdges3,hEdges4⟩:=support_edges154 hm hE hB hP hS hCP hCS
  obtain ⟨hRM,hRPh,hRP,hCRT⟩:=cofactor_phi_crt154 hR hr hs hrs hp hq hpq.ne
    hrp (by omega) hcp hcq hU hAB hphi hPU
  have hMC:MomentConstraints154 r p q m B:=
    ⟨hP,hS,hCP,hCS,fun _ hl=>phi_divisor154 hP hl,fun _ hl=>sigma_divisor154 hS hl,
      hCommon,hRoot,hCG,hPR,hSR,hPU,hSU,hEdges,hEdges2,hEdges3,hEdges4,hRM,hRPh,hRP,hCRT⟩
  have hGap11:=gap_ratio152 hR hB (by decide:0<7) hSharp.le
      (by decide:200*16^2 ≤ 99*11*7^2) hH
  have hE0:r*(p+q-1) ≤ p*q:=by
    have J:=hLo
    zify[hp.one_le,hrp.le] at J
    zify[show 1 ≤ p+q by have:=hp.two_le;omega]
    nlinarith only[J]
  have hAsym:=asymptotic_p154 hR hp.pos hpq.le hE0 hSharp hDef
  have hDeficit:=near_max_deficit154 hB hQuarter hBM hr24 hB12
  have hDouble:((p:ℤ)∣doublePoly154 ((p:ℤ)-2*r)):=doubled_gap154 (by omega:1 ≤ r) hBM
  have hSigned:=signed_gap_bound154 hR hrp hBM
  have hGC:GapConstraints154 r p m B:=⟨hGap11,hAsym,hDeficit,hDouble,hSigned⟩
  exact ⟨hj,hd,hR,hr24,p,q,m,B,hCopy,hBig,hQuarter,hSharp,hAvoid,hExact,hMC,hGC⟩

end Pair78

namespace Pair78

private theorem product156 {m:ℕ} (hm:m ≠ 0)
    (he:∀ t ∈ m.primeFactors,m.factorization t=1):
    (∏ t ∈ m.primeFactors,t)=m := by
  have H:=Nat.prod_factorization_pow_eq_self hm
  rw[Nat.prod_factorization_eq_prod_primeFactors] at H
  calc
    (∏ t ∈ m.primeFactors,t)=∏ t ∈ m.primeFactors,t^m.factorization t:=by
      apply Finset.prod_congr rfl
      intro t ht
      rw[he t ht,pow_one]
    _=m:=H

/-- Each simple prime contributes a separate lower bound to the
totient deficit of a squarefree cofactor. -/
private theorem prime_totient156 {m t:ℕ} (hm:m ≠ 0)
    (he:∀ v ∈ m.primeFactors,m.factorization v=1) (ht:t ∈ m.primeFactors):
    t*m.totient ≤ (t-1)*m := by
  have hP:=(squarefree_moments154 hm he).1
  have hM:=product156 hm he
  rw[←Finset.mul_prod_erase _ _ ht] at hP hM
  have H: (∏ v ∈ m.primeFactors.erase t,(v-1)) ≤ 
      ∏ v ∈ m.primeFactors.erase t,v := by
    exact Finset.prod_le_prod' (fun v _=>Nat.sub_le v 1)
  have I:=Nat.mul_le_mul_left (t*(t-1)) H
  have P:=congrArg (fun x:ℕ=>t*x) hP
  have M:=congrArg (fun x:ℕ=>(t-1)*x) hM
  nlinarith only[I,P,M]

/-- Every simple prime is separated from the upper repeated prime by
a bound depending on the exact carrier slope, not on a finite search. -/
theorem cofactor_prime_bound156 {r p q m B t:ℕ}
    (hR:4096 ≤ r) (hp:0 < p) (hq:0 < q) (hBW:B < p*q)
    (hm:m ≠ 0) (he:∀ v ∈ m.primeFactors,m.factorization v=1)
    (hE:r*(p+q-1) ≤ p*q)
    (hP:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hDef:(p*q-r*(p+q-1))^2*(p*q)*r^3 ≤ m.primeFactors.card*(r^2+64)*(p*q)^3)
    (ht:t ∈ m.primeFactors):
    beta154 r p q*(m / t) ≤ (p*q-r*(p+q-1))*t*(m / t)+B ∧
      beta154 r p q ≤ (p*q-r*(p+q-1))*t+B ∧
      r^3*(r-2)^2  <  m.primeFactors.card*(r^2+64)*t^2 := by
  let W:=p*q
  let E:=W-r*(p+q-1)
  let A:=(r-1)*W
  let b:=beta154 r p q
  let k:=m.primeFactors.card
  have hW:0 < W:=Nat.mul_pos hp hq
  have hM:0 < m:=Nat.pos_of_ne_zero hm
  have hT:0 < t:=(Nat.prime_of_mem_primeFactors ht).pos
  have hA:0 < A:=Nat.mul_pos (by omega) hW
  have hRel:b=A+E:=by
    have H:=Nat.sub_add_cancel hE
    have hBeta:b+r*(p+q-1)=r*W:=by
      dsimp[b,beta154,W]
      zify [show 1 ≤ p by omega,show 1 ≤ q by omega,show 1 ≤ p+q by omega]
      ring
    have hA':A+W=r*W:=by
      dsimp[A]
      zify [show 1 ≤ r by omega]
      ring
    change E+r*(p+q-1)=W at H
    omega
  -- Use the squarefree product bound in the exact first moment.
  have hTph:=prime_totient156 hm he ht
  change A*m=b*m.totient+B at hP
  have H1:=Nat.mul_le_mul_left b hTph
  have H2:=congrArg (fun x:ℕ=>t*x) hP
  have H3: t-1+1=t:=Nat.sub_add_cancel (by omega)
  have H4:=congrArg (fun x:ℕ=>b*m*x) H3
  have H5:=congrArg (fun x:ℕ=>t*m*x) hRel
  have E1:b*m ≤ E*t*m+t*B:=by
    nlinarith only[H1,H2,H4,H5]
  obtain ⟨v,hv⟩:=Nat.dvd_of_mem_primeFactors ht
  have hv0:0 < v:=by
    by_contra! h
    have E:v=0:=by omega
    rw[E,mul_zero] at hv
    exact hm hv
  have hBV:t*(b*v) ≤ t*(E*t*v+B):=by rw[hv] at E1;nlinarith only[E1]
  have hBV':b*v ≤ E*t*v+B:=Nat.le_of_mul_le_mul_left hBV hT
  have h1:b ≤ E*t+B:=by
    by_contra! h
    have hX:=Nat.mul_lt_mul_of_pos_right h hv0
    have hY:B ≤ B*v:=by simpa using Nat.mul_le_mul_left B (show 1 ≤ v by omega)
    nlinarith only[hBV',hX,hY]
  change B < W at hBW
  have hA2:(r-2)*W+W=A:=by
    dsimp[A]
    have H: r-2+1=r-1:=by omega
    calc
      (r-2)*W+W=(r-2+1)*W:=by ring
      _=(r-1)*W:=by rw[H]
  have hL0:(r-2)*W < E*t:=by omega
  have hSq:((r-2)*W)^2  <  (E*t)^2:=Nat.pow_lt_pow_left hL0 (by decide)
  have hL:=Nat.mul_lt_mul_of_pos_right hSq (Nat.mul_pos hW (pow_pos (by omega:0 < r) 3))
  have hD:=Nat.mul_le_mul_right (t^2) hDef
  have hI: W^3*(r^3*(r-2)^2) < W^3*(k*(r^2+64)*t^2):=by
    change E^2*W*r^3*t^2 ≤ k*(r^2+64)*W^3*t^2 at hD
    nlinarith only[hL,hD]
  have hDiv:m / t=v:=by rw[hv,Nat.mul_div_cancel_left _ hT]
  exact ⟨by simpa only[hDiv] using hBV',h1,Nat.lt_of_mul_lt_mul_left hI⟩

end Pair78

namespace Pair78

private theorem cofactor_card156 {u p q m:ℕ} (hp:0 < p) (hq:0 < q) (hm:m ≠ 0)
    (hU:u=p^2*q^2*m)
    (hc:3 ≤ (u.primeFactors.filter fun t=>Odd (u.factorization t)).card):
    3 ≤ m.primeFactors.card := by
  apply hc.trans
  apply Finset.card_le_card
  intro t ht
  have H:Odd (u.factorization t):=(Finset.mem_filter.mp ht).2
  by_contra h
  have h0:m.factorization t=0:=by
    apply Finsupp.notMem_support_iff.mp
    simpa only[Nat.support_factorization] using h
  rw[hU,Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hp.ne') (pow_ne_zero _ hq.ne')) hm,
    Nat.factorization_mul (pow_ne_zero _ hp.ne') (pow_ne_zero _ hq.ne'),
    Nat.factorization_pow,Nat.factorization_pow] at H
  simp only[Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,h0,Nat.add_zero] at H
  rcases H with ⟨z,hz⟩
  omega

private theorem r2square156 {r:ℕ} (hR:4096 ≤ r):
    (r-2)^2+4*r=r^2+4 := by
  zify [show 2 ≤ r by omega]
  ring

/-- A uniform consequence of the cardinality bound: every simple
prime of the lower cofactor is strictly above seven upper bases. -/
theorem cofactor_sep156 {r k t:ℕ} (hR:4096 ≤ r) (hK:64*k < r)
    (hD:r^3*(r-2)^2 < k*(r^2+64)*t^2):7*r < t := by
  have hR2:4096*r ≤ r^2:=by
    have H:=Nat.mul_le_mul_right r hR
    nlinarith only[H]
  have hPoly:49*(r^2+64) ≤ 64*(r-2)^2:=by
    nlinarith only[r2square156 hR,hR2,hR]
  by_contra! hT
  have hTS:=Nat.pow_le_pow_left hT 2
  have h1:=Nat.mul_le_mul_right (64*(r^2+64)*t^2) hK.le
  have h2:=Nat.mul_le_mul_left (r*(r^2+64)) hTS
  have h3:=Nat.mul_le_mul_left (r^3) hPoly
  have h4:=Nat.mul_lt_mul_of_pos_left hD (by decide:0 < 64)
  nlinarith only[h1,h2,h3,h4]

private theorem cofactor_three156 {r t:ℕ} (hR:4096 ≤ r)
    (hD:r^3*(r-2)^2 < 3*(r^2+64)*t^2):r^3 < 4*t^2 := by
  have hR2:4096*r ≤ r^2:=by
    have H:=Nat.mul_le_mul_right r hR
    nlinarith only[H]
  have hPoly:3*(r^2+64) ≤ 4*(r-2)^2:=by
    nlinarith only[r2square156 hR,hR2,hR]
  by_contra! h
  have h1:=Nat.mul_le_mul_right ((r-2)^2) h
  have h2:=Nat.mul_le_mul_right (t^2) hPoly
  nlinarith only[hD,h1,h2]

private theorem sigmaCarrier_bound156 {r:ℕ} (hR:4096 ≤ r):
    0 < sigmaCarrier154 r ∧ sigmaCarrier154 r < 2*r^4 := by
  unfold sigmaCarrier154
  constructor
  · omega
  · have R1:4096*r ≤ r^2:=by simpa [pow_two] using (Nat.mul_le_mul_right r hR)
    have R2:4096*r^2 ≤ r^3:=by
      have H:=Nat.mul_le_mul_right (r^2) hR
      nlinarith only[H]
    have R3:4096*r^3 ≤ r^4:=by
      have H:=Nat.mul_le_mul_right (r^3) hR
      nlinarith only[H]
    nlinarith only[R1,R2,R3,hR]

/-- Three simple factors already suffice for the cofactor to dominate
the entire sigma carrier; at least four use the uniform separation. -/
theorem cofactor_mass156 {r m:ℕ} (hR:4096 ≤ r) (hm:m ≠ 0)
    (he:∀ t ∈ m.primeFactors,m.factorization t=1)
    (hk:3 ≤ m.primeFactors.card)
    (hSep:∀ t ∈ m.primeFactors,7*r < t)
    (hD:∀ t ∈ m.primeFactors,r^3*(r-2)^2 < m.primeFactors.card*(r^2+64)*t^2):
    2*r^4 < m := by
  let k:=m.primeFactors.card
  have hM:=product156 hm he
  by_cases h4:4 ≤ k
  · have H0: (7*r)^k ≤ ∏ t ∈ m.primeFactors,t:=
      Finset.pow_card_le_prod _ _ _ (fun t ht=>(hSep t ht).le)
    rw[hM] at H0
    have H1:(7*r)^4 ≤ (7*r)^k:=Nat.pow_le_pow_right (by omega) h4
    have H2:2*r^4 < (7*r)^4:=by
      have J:0 < r^4:=pow_pos (by omega) _
      nlinarith only[J]
    exact H2.trans_le (H1.trans H0)
  · have h3:k=3:=by dsimp[k] at *;omega
    have HP:∀ t ∈ m.primeFactors,r^3 ≤ 4*t^2:=by
      intro t ht
      have D:=hD t ht
      change r^3*(r-2)^2 < k*(r^2+64)*t^2 at D
      rw[h3] at D
      exact (cofactor_three156 hR D).le
    have H: (∏ t ∈ m.primeFactors,r^3) ≤ ∏ t ∈ m.primeFactors,4*t^2:=
      Finset.prod_le_prod' HP
    rw[Finset.prod_const,Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_pow,hM] at H
    change (r^3)^k ≤ 4^k*m^2 at H
    rw[h3] at H
    have hR8:256*r^8 < r^9:=by
      have I:=Nat.mul_lt_mul_of_pos_right (show 256 < r by omega) (pow_pos (by omega:0 < r) 8)
      nlinarith only[I]
    by_contra! h
    have J:=Nat.pow_le_pow_left h 2
    nlinarith only[H,hR8,J]

/-- The exceptionally allowed plus-one edges can originate from at most
three cofactor primes, since their distinct product divides the carrier. -/
theorem sigma_exception156 {r m:ℕ} (hR:4096 ≤ r)
    (hSep:∀ t ∈ m.primeFactors,7*r < t):
    (m.primeFactors.filter fun t=>t ∣ sigmaCarrier154 r).card ≤ 3 := by
  let S:=m.primeFactors.filter fun t=>t ∣ sigmaCarrier154 r
  have hS:∀ t ∈ S,t.Prime:=fun t ht=>Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp ht).1
  have hD: (∏ t ∈ S,t) ∣ sigmaCarrier154 r := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro a ha b hb hab
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS a ha) (hS b hb)).mpr hab)
    · intro a ha
      exact (Finset.mem_filter.mp ha).2
  have hC:=sigmaCarrier_bound156 hR
  have hProd:=Nat.le_of_dvd hC.1 hD
  have H0:(7*r)^S.card ≤ ∏ t ∈ S,t:=Finset.pow_card_le_prod _ _ _
    (fun t ht=>(hSep t (Finset.mem_filter.mp ht).1).le)
  change S.card ≤ 3
  by_contra! h
  have H1:(7*r)^4 ≤ (7*r)^S.card:=Nat.pow_le_pow_right (by omega) (by omega)
  have H2:2*r^4 < (7*r)^4:=by
    have J:0 < r^4:=pow_pos (by omega) _
    nlinarith only[J]
  omega

end Pair78

namespace Pair78

private def defectExtra156 (r s:ℕ):ℕ:=
  r^7+4*r^5*s+8*r^5+8*r^4*s+15*r^4+12*r^3*s+12*r^2*s

/-- The large cofactor makes the upper simple prime extremely large
relative to the repeated prime. This is obtained from the exact product,
not an analytic approximation. -/
theorem cofactor_upper_prime156 {u r s p q m:ℕ}
    (hR:4096 ≤ r) (hrp:r < p) (hpq:p < q)
    (hU:u=p^2*q^2*m) (hab:u+6=r^2*s) (hm:2*r^4 < m):
    2*(p*q)^2*r^2 < s ∧ 2*r^6 < s := by
  let W:=p*q
  have hW:0 < W:=Nat.mul_pos (by omega) (by omega)
  have hW2: r^2 < W:=by
    have H:=Nat.mul_lt_mul_of_pos_right hrp (by omega:0 < r)
    have J:=Nat.mul_le_mul_left p (show r ≤ q by omega)
    dsimp[W]
    nlinarith only[H,J]
  have hScale:=Nat.mul_lt_mul_of_pos_left hm (pow_pos hW 2)
  have hUs:u=W^2*m:=by rw[hU];dsimp[W];ring
  have h1:2*W^2*r^4 < r^2*s:=by nlinarith only[hScale,hUs,hab]
  have h2: r^2*(2*W^2*r^2) < r^2*s:=by nlinarith only[h1]
  have h3:=Nat.lt_of_mul_lt_mul_left h2
  have h4:=Nat.pow_lt_pow_left hW2 (by decide:2 ≠ 0)
  have h5:=Nat.mul_lt_mul_of_pos_right h4 (show 0 < 2*r^2 by positivity)
  have h6:2*r^6 < 2*W^2*r^2:=by nlinarith only[h5]
  exact ⟨h3,h6.trans h3⟩

private theorem defect_exact156 {u r s:ℕ} (hr:r.Prime) (hs:s.Prime) (hrs:r ≠ s)
    (hab:u+6=r^2*s) (hphi:(u+6).totient=u.totient+12) (hsig:σ 1 (u+6)=σ 1 u+4):
    u.totient*σ 1 u ≤ u^2 ∧
      r^3*(u^2-u.totient*σ 1 u)+36=u^2+defectExtra156 r s := by
  have hPhiN:u.totient+12=r*(r-1)*(s-1):=by
    rw[←hphi,hab,Nat.totient_mul (((Nat.coprime_primes hr hs).mpr hrs).pow_left _),
       Nat.totient_prime_pow hr (by decide:0 < 2),Nat.totient_prime hs,pow_one]
  have hS0 (t:ℕ)(ht:t.Prime):σ 1 (t^2)=t^2+t+1:=by
    rw[sigma_one_apply_prime_pow ht]
    norm_num[Finset.sum_range_succ,pow_succ]
    ring
  have hS1 (t:ℕ)(ht:t.Prime):σ 1 t=t+1:=by
    simpa[Finset.sum_range_succ,add_comm] using (sigma_one_apply_prime_pow (i:=1) ht)
  have hSigN:σ 1 u+4=(r^2+r+1)*(s+1):=by
    rw[←hsig,hab,isMultiplicative_sigma.map_mul_of_coprime (((Nat.coprime_primes hr hs).mpr hrs).pow_left _),hS0 r hr,hS1 s hs]
  have hUZ0:(u:ℤ)+6=(r:ℤ)^2*s:=by exact_mod_cast hab
  have hUZ:(u:ℤ)=(r:ℤ)^2*s-6:=by omega
  have hPhi:(u.totient:ℤ)=(r:ℤ)*((r:ℤ)-1)*((s:ℤ)-1)-12:=by
    zify[hr.one_le,hs.one_le] at hPhiN
    omega
  have hSig:(σ 1 u:ℤ)=((r:ℤ)^2+r+1)*((s:ℤ)+1)-4:=by
    zify at hSigN
    omega
  have hDef:(u:ℤ)^2-(u.totient:ℤ)*(σ 1 u:ℤ)=
      (r:ℤ)^4+4*(r:ℤ)^2*s+8*(r:ℤ)^2+r*(s:ℤ)^2+8*(r:ℤ)*s+15*r+12*s:=by
    rw[hUZ,hPhi,hSig]
    ring
  have hNonneg:0 ≤ (r:ℤ)^4+4*(r:ℤ)^2*s+8*(r:ℤ)^2+r*(s:ℤ)^2+8*(r:ℤ)*s+15*r+12*s:=by positivity
  have hLe:u.totient*σ 1 u ≤ u^2:=by
    have H:(u.totient:ℤ)*(σ 1 u:ℤ) ≤ (u:ℤ)^2:=by linarith only[hDef,hNonneg]
    exact_mod_cast H
  have hId:(r:ℤ)^3*((u:ℤ)^2-(u.totient:ℤ)*(σ 1 u:ℤ))+36=
      (u:ℤ)^2+((defectExtra156 r s:ℕ):ℤ):=by
    rw[hUZ]
    dsimp[defectExtra156]
    push_cast
    rw[hPhi,hSig]
    ring
  refine ⟨hLe,?_⟩
  zify [hLe]
  exact hId

private theorem defect_extra_bound156 {r s:ℕ} (hR:4096 ≤ r) (hS:2*r^6 < s):
    defectExtra156 r s ≤ 5*r^5*s := by
  have hR2:4096*r ≤ r^2:=by
    have H:=Nat.mul_le_mul_right r hR
    nlinarith only[H]
  have hR3:4096*r^2 ≤ r^3:=by
    have H:=Nat.mul_le_mul_right (r^2) hR
    nlinarith only[H]
  have hR4:4096*r^3 ≤ r^4:=by
    have H:=Nat.mul_le_mul_right (r^3) hR
    nlinarith only[H]
  have hR5:4096*r^4 ≤ r^5:=by
    have H:=Nat.mul_le_mul_right (r^4) hR
    nlinarith only[H]
  have hR6:4096*r^5 ≤ r^6:=by
    have H:=Nat.mul_le_mul_right (r^5) hR
    nlinarith only[H]
  have hS2:4*r^2 ≤ s:=by nlinarith only[hR2,hR3,hR4,hR5,hR6,hS]
  have hS32:32 ≤ s:=by nlinarith only[hR2,hS2,hR]
  have A:=Nat.mul_le_mul_right (r^5) hS2
  have B:=Nat.mul_le_mul_right (r^5) hS32
  have C:=Nat.mul_le_mul_right (r^4*s) (show 32 ≤ r by omega)
  have D:=Nat.mul_le_mul_right (r^4) (show 240 ≤ r*s by
    have H:=Nat.mul_le_mul_right s (show 4096 ≤ r by omega)
    nlinarith only[H,hS32])
  have E:=Nat.mul_le_mul_right (r^3*s) (show 192 ≤ r^2 by nlinarith only[hR2,hR])
  have F:=Nat.mul_le_mul_right (r^2*s) (show 192 ≤ r^3 by nlinarith only[hR2,hR3,hR])
  unfold defectExtra156
  nlinarith only[A,B,C,D,E,F]

/-- At the improved scale the normalized arithmetic-function defect
is at most r^(-3)+3*r^(-8), uniformly throughout the close sector. -/
theorem sharp_defect156 {u r s:ℕ} (hr:r.Prime) (hs:s.Prime) (hrs:r ≠ s)
    (hR:4096 ≤ r) (hS:2*r^6 < s)
    (hab:u+6=r^2*s) (hphi:(u+6).totient=u.totient+12) (hsig:σ 1 (u+6)=σ 1 u+4):
    r^8*(u^2-u.totient*σ 1 u) ≤ (r^5+3)*u^2 := by
  have hExtra:=defect_extra_bound156 hR hS
  have hId:=(defect_exact156 hr hs hrs hab hphi hsig).2
  let D:=u^2-u.totient*σ 1 u
  change r^3*D+36=u^2+defectExtra156 r s at hId
  have hR2:4096*r ≤ r^2:=by
    have H:=Nat.mul_le_mul_right r hR
    nlinarith only[H]
  have hUs:120 ≤ r^2*s:=by
    have H:=Nat.mul_le_mul_right s hR2
    have J:=Nat.mul_le_mul_left r (show 1 ≤ s by omega)
    nlinarith only[H,J,hR]
  have hU:19*r^2*s ≤ 20*u:=by nlinarith only[hUs,hab]
  have hU2:=Nat.pow_le_pow_left hU 2
  have hsI:=Nat.mul_lt_mul_of_pos_right hS (Nat.mul_pos (pow_pos hr.pos 4) hs.pos)
  have hB:=Nat.mul_le_mul_right (r^5) hExtra
  have hScale:=Nat.mul_le_mul_left 3 hU2
  have hMass: 5*r^10*s ≤ 3*u^2:=by
    nlinarith only[hsI,hScale]
  have hI:=congrArg (fun x:ℕ=>r^5*x) hId
  change r^8*D ≤ (r^5+3)*u^2
  nlinarith only[hB,hMass,hI,Nat.zero_le (36*r^5)]

end Pair78

namespace Pair78

private theorem squarefree_deficit140 (S:Finset ℕ) (h:∀ p ∈ S,2 ≤ p):
    let U:ℤ:=∏ p ∈ S,(p:ℤ)
    let P:ℤ:=∏ p ∈ S,((p:ℤ)-1)
    let Q:ℤ:=∏ p ∈ S,((p:ℤ)+1)
    0 ≤ U^2-P*Q ∧ (U-P)^2 ≤ (S.card:ℤ)*(U^2-P*Q) := by
  classical
  induction S using Finset.induction_on with
  | empty=>simp
  | @insert p S hp ih=>
    have hP:2 ≤ (p:ℤ):=by exact_mod_cast h p (Finset.mem_insert_self _ _)
    have hS (q:ℕ)(hq:q ∈ S):2 ≤ q:=h q (Finset.mem_insert_of_mem hq)
    let U:ℤ:=∏ q ∈ S,(q:ℤ)
    let P:ℤ:=∏ q ∈ S,((q:ℤ)-1)
    let Q:ℤ:=∏ q ∈ S,((q:ℤ)+1)
    let A:=U-P
    let D:=U^2-P*Q
    let k:ℤ:=S.card
    have hI:0 ≤ D ∧ A^2 ≤ k*D:=ih hS
    have hk:0 ≤ k:=by dsimp[k];positivity
    have hD:0 ≤ ((p:ℤ)^2-1)*D+U^2:=by
      have hR:0 ≤ ((p:ℤ)-1)*((p:ℤ)+1):=mul_nonneg (by omega) (by omega)
      have hR':0 ≤ (p:ℤ)^2-1:=by nlinarith only[hR]
      exact add_nonneg (mul_nonneg hR' hI.1) (sq_nonneg _)
    simp only [Finset.prod_insert hp,Finset.card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one]
    change 0 ≤ ((p:ℤ)*U)^2-(((p:ℤ)-1)*P)*(((p:ℤ)+1)*Q) ∧
      ((p:ℤ)*U-((p:ℤ)-1)*P)^2 ≤ (k+1)*(((p:ℤ)*U)^2-(((p:ℤ)-1)*P)*(((p:ℤ)+1)*Q))
    have hNewD:((p:ℤ)*U)^2-(((p:ℤ)-1)*P)*(((p:ℤ)+1)*Q)=((p:ℤ)^2-1)*D+U^2:=by dsimp[D];ring
    have hNewA:(p:ℤ)*U-((p:ℤ)-1)*P=((p:ℤ)-1)*A+U:=by dsimp[A];ring
    rw[hNewD,hNewA]
    refine ⟨hD,?_⟩
    by_cases h0:k=0
    · have hA:A=0:=by
        rw[h0,zero_mul] at hI
        by_contra H
        have hPos:=sq_pos_of_ne_zero H
        nlinarith only[hI.2,hPos]
      rw[hA,h0]
      simp only[mul_zero,zero_add,one_mul]
      have hR:0 ≤ ((p:ℤ)-1)*((p:ℤ)+1):=mul_nonneg (by omega) (by omega)
      have H:=mul_nonneg (show 0 ≤ (p:ℤ)^2-1 by nlinarith only[hR]) hI.1
      linarith only[H]
    have hk0:0  <  k:=by omega
    let y:ℤ:=(p:ℤ)-1
    have hPos:0 ≤ (k+1)*y^2*(k*D-A^2):=mul_nonneg (mul_nonneg (by omega) (sq_nonneg _)) (sub_nonneg.mpr hI.2)
    have hSquare:=sq_nonneg (y*A-k*U)
    have hEq:k*((k+1)*(y^2*D+U^2)-(y*A+U)^2)=
        (k+1)*y^2*(k*D-A^2)+(y*A-k*U)^2:=by ring
    have hW:0 ≤ k*((k+1)*(y^2*D+U^2)-(y*A+U)^2):=by rw[hEq];exact add_nonneg hPos hSquare
    have hW':0 ≤ (k+1)*(y^2*D+U^2)-(y*A+U)^2:=
      nonneg_of_mul_nonneg_right hW hk0
    have hExtra:0 ≤ (2*(p:ℤ)-2)*D:=mul_nonneg (by omega) hI.1
    have hCompare:y^2*D+U^2 ≤ ((p:ℤ)^2-1)*D+U^2:=by
      dsimp[y]
      nlinarith only[hExtra]
    have hScaled:=mul_le_mul_of_nonneg_left hCompare (show 0 ≤ k+1 by omega)
    dsimp[y] at hW' hScaled
    linarith only[hW',hScaled]

private theorem two_square_algebra144 {p q M P Q U V T k:ℤ}
    (hp:2 ≤ p) (hq:2 ≤ q) (hk:0 ≤ k)
    (hU:U=p^2*q^2*M) (hV:V=p*(p-1)*q*(q-1)*P)
    (hT:T=(p^2+p+1)*(q^2+q+1)*Q)
    (hI:(M-P)^2 ≤ k*(M^2-P*Q)):
    p*q*(p*q*(U-V)-(p+q-1)*U)^2 ≤ 
      k*((p*q)^3*(U^2-V*T)-(p^3+q^3-1)*U^2) := by
  let X:=p*q*(U-V)-(p+q-1)*U
  let D:=(p*q)^3*(U^2-V*T)-(p^3+q^3-1)*U^2
  have hp0:0  <  p-1:=by omega
  have hq0:0  <  q-1:=by omega
  have hpF:p*(p-1)^2 ≤ p^3-1:=by
    nlinarith only[hp,mul_nonneg (show 0 ≤ p-2 by omega) (show 0 ≤ p+1 by omega)]
  have hqF:q*(q-1)^2 ≤ q^3-1:=by
    nlinarith only[hq,mul_nonneg (show 0 ≤ q-2 by omega) (show 0 ≤ q+1 by omega)]
  have hpF0:0 ≤ p*(p-1)^2:=mul_nonneg (by omega) (sq_nonneg _)
  have hqF0:0 ≤ q*(q-1)^2:=mul_nonneg (by omega) (sq_nonneg _)
  have hpF1:0 ≤ p^3-1:=hpF0.trans hpF
  have hqF1:0 ≤ q^3-1:=hqF0.trans hqF
  have hBoth: (p*q)*((p-1)^2*(q-1)^2) ≤ (p^3-1)*(q^3-1):=by
    have H:=mul_le_mul hpF hqF hqF0 hpF1
    nlinarith only[H]
  have hF:0 ≤ (p*q)^4*((p-1)^2*(q-1)^2)*((p^3-1)*(q^3-1)):=
    mul_nonneg (by positivity) (mul_nonneg hpF1 hqF1)
  have hS:=mul_le_mul_of_nonneg_right hI hF
  have hX:X=p^2*q^2*(p-1)*(q-1)*(M-P):=by
    dsimp[X];rw[hU,hV];ring
  have hD:D=(p*q)^4*((p^3-1)*(q^3-1))*(M^2-P*Q):=by
    dsimp[D];rw[hU,hV,hT];ring
  have hE:X^2*((p^3-1)*(q^3-1)) ≤ k*((p-1)^2*(q-1)^2)*D:=by
    rw[hX,hD]
    nlinarith only[hS]
  have hB:=mul_le_mul_of_nonneg_right hBoth (sq_nonneg X)
  have hC:(p*q*X^2)*((p-1)^2*(q-1)^2) ≤ (k*D)*((p-1)^2*(q-1)^2):=by
    nlinarith only[hE,hB]
  exact le_of_mul_le_mul_right hC (mul_pos (pow_pos hp0 _) (pow_pos hq0 _))

private theorem two_square_scale156 {r p q U A D k:ℤ}
    (hr:11 ≤ r) (hp:2 ≤ p) (hq:2 ≤ q) (hU:0  <  U)
    (hk:0 ≤ k) (hA:U ≤ r*A) (hE:r*(p+q-1) ≤ p*q)
    (hCap:r^8*D ≤ (r^5+3)*U^2)
    (hI:p*q*(p*q*A-(p+q-1)*U)^2 ≤ 
      k*((p*q)^3*D-(p^3+q^3-1)*U^2)):
    (p*q-r*(p+q-1))^2*(p*q)*r^6+k*(p^3+q^3-1)*r^8 ≤ 
      k*(r^5+3)*(p*q)^3 := by
  let E:=p*q-r*(p+q-1)
  let X:=p*q*A-(p+q-1)*U
  have hR:0 ≤ E*U:=mul_nonneg (sub_nonneg.mpr hE) hU.le
  have hX:E*U ≤ r*X:=by
    dsimp[E,X]
    nlinarith only[mul_le_mul_of_nonneg_left hA (show 0 ≤ p*q by positivity)]
  have hX2:(E*U)^2 ≤ (r*X)^2:=by
    nlinarith only[mul_nonneg (show 0 ≤ r*X-E*U by omega) (show 0 ≤ r*X+E*U by omega)]
  change p*q*X^2 ≤ _ at hI
  have hS1:=mul_le_mul_of_nonneg_right hX2 (show 0 ≤ p*q by positivity)
  have hS2:=mul_le_mul_of_nonneg_right hI (sq_nonneg r)
  have hS3:E^2*(p*q)*U^2 ≤ k*r^2*((p*q)^3*D-(p^3+q^3-1)*U^2):=by
    nlinarith only[hS1,hS2]
  have hS4:=mul_le_mul_of_nonneg_right hS3 (show 0 ≤ r^8 by positivity)
  have hS5:=mul_le_mul_of_nonneg_right hCap (show 0 ≤ k*r^2*(p*q)^3 by positivity)
  have hS6:(E^2*(p*q)*r^6+k*(p^3+q^3-1)*r^8)*(r^2*U^2) ≤ 
      (k*(r^5+3)*(p*q)^3)*(r^2*U^2):=by nlinarith only[hS4,hS5]
  exact le_of_mul_le_mul_right hS6 (show 0  <  r^2*U^2 by positivity)

set_option maxRecDepth 10000 in
private theorem two_square_split144 {u p q m:ℕ} (hp:p.Prime) (hq:q.Prime) (hm:m ≠ 0)
    (hpq:p ≠ q) (hcp:p.Coprime m) (hcq:q.Coprime m) (hU:u=p^2*q^2*m)
    (hE:∀ t ∈ m.primeFactors,m.factorization t=1):
    let U:ℤ:=u
    let A:ℤ:=U-u.totient
    let D:ℤ:=U^2-(u.totient:ℤ)*(σ 1 u:ℤ)
    let k:ℤ:=m.primeFactors.card
    (p:ℤ)*q*((p:ℤ)*q*A-((p:ℤ)+q-1)*U)^2 ≤ 
      k*(((p:ℤ)*q)^3*D-((p:ℤ)^3+(q:ℤ)^3-1)*U^2) := by
  have hProd:=(product156 hm hE).symm
  obtain ⟨hPhProd,hSgProd⟩:=squarefree_moments154 hm hE
  have hMZ:(m:ℤ)=∏ q ∈ m.primeFactors,(q:ℤ):=by
    calc
      (m:ℤ)=((∏ q ∈ m.primeFactors,q):ℕ):=congrArg (fun x:ℕ=>(x:ℤ)) hProd
      _=_:=Nat.cast_prod _ _
  have hPZ:(m.totient:ℤ)=∏ q ∈ m.primeFactors,((q:ℤ)-1):=by
    rw[hPhProd,Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro q hq
    exact Nat.cast_sub (Nat.prime_of_mem_primeFactors hq).one_le
  have hQZ:(σ 1 m:ℤ)=∏ q ∈ m.primeFactors,((q:ℤ)+1):=by
    rw[hSgProd,Nat.cast_prod]
    push_cast <;> rfl
  have hI:=squarefree_deficit140 m.primeFactors (fun q hq=>(Nat.prime_of_mem_primeFactors hq).two_le)
  change 0 ≤ (∏ q ∈ m.primeFactors,(q:ℤ))^2-(∏ q ∈ m.primeFactors,((q:ℤ)-1))*(∏ q ∈ m.primeFactors,((q:ℤ)+1)) ∧
    ((∏ q ∈ m.primeFactors,(q:ℤ))-(∏ q ∈ m.primeFactors,((q:ℤ)-1)))^2 ≤ 
      (m.primeFactors.card:ℤ)*((∏ q ∈ m.primeFactors,(q:ℤ))^2-(∏ q ∈ m.primeFactors,((q:ℤ)-1))*(∏ q ∈ m.primeFactors,((q:ℤ)+1))) at hI
  rw[←hMZ,←hPZ,←hQZ] at hI
  have hPQ:Nat.Coprime (p^2) (q^2):=(((Nat.coprime_primes hp hq).mpr hpq).pow_left 2).pow_right 2
  have hCM:Nat.Coprime (p^2*q^2) m:=Nat.Coprime.mul_left (hcp.pow_left _) (hcq.pow_left _)
  have hPh:u.totient=p*(p-1)*q*(q-1)*m.totient:=by
    rw[hU,Nat.totient_mul hCM,Nat.totient_mul hPQ,
      Nat.totient_prime_pow hp (by decide:0  <  2),Nat.totient_prime_pow hq (by decide:0  <  2)]
    ring
  have hS0 (t:ℕ)(ht:t.Prime):σ 1 (t^2)=t^2+t+1:=by
    rw[sigma_one_apply_prime_pow ht]
    norm_num [Finset.sum_range_succ,pow_succ]
    ring
  have hSig:σ 1 u=(p^2+p+1)*(q^2+q+1)*σ 1 m:=by
    rw[hU,isMultiplicative_sigma.map_mul_of_coprime hCM,isMultiplicative_sigma.map_mul_of_coprime hPQ,hS0 p hp,hS0 q hq]
  have hUZ:(u:ℤ)=(p:ℤ)^2*(q:ℤ)^2*m:=by exact_mod_cast hU
  have hPhZ:(u.totient:ℤ)=(p:ℤ)*((p:ℤ)-1)*(q:ℤ)*((q:ℤ)-1)*(m.totient:ℤ):=by
    zify [hp.one_le,hq.one_le] at hPh
    exact hPh
  have hSigZ:(σ 1 u:ℤ)=((p:ℤ)^2+p+1)*((q:ℤ)^2+q+1)*(σ 1 m:ℤ):=by exact_mod_cast hSig
  exact two_square_algebra144 (show 2 ≤ (p:ℤ) by exact_mod_cast hp.two_le)
    (show 2 ≤ (q:ℤ) by exact_mod_cast hq.two_le) (Int.natCast_nonneg _) hUZ hPhZ hSigZ hI.2

theorem two_square_gap156 {u r s p q m:ℕ} (hu0:u ≠ 0)
    (hr:r.Prime) (hs:s.Prime) (hrs:r ≠ s) (hR:4096 ≤ r)
    (hS:2*r^6 < s)
    (hab:u+6=r^2*s) (hphi:(u+6).totient=u.totient+12)
    (hsig:σ 1 (u+6)=σ 1 u+4)
    (hp:p.Prime) (hq:q.Prime) (hm:m ≠ 0) (hpq:p ≠ q)
    (hcp:p.Coprime m) (hcq:q.Coprime m)
    (hU:u=p^2*q^2*m) (hE:∀ t ∈ m.primeFactors,m.factorization t=1)
    (hGapP:r*(p+q-1) ≤ p*q):
    let k:=m.primeFactors.card
    (p*q-r*(p+q-1))^2*(p*q)*r^6+k*(p^3+q^3-1)*r^8 ≤ 
      k*(r^5+3)*(p*q)^3 := by
  have hrZ:11 ≤ (r:ℤ):=by exact_mod_cast (show 11 ≤ r by omega)
  have hUZ:(u:ℤ)+6=(r:ℤ)^2*s:=by exact_mod_cast hab
  have hPhiN:u.totient+12=r*(r-1)*(s-1):=by
    rw[←hphi,hab,Nat.totient_mul (((Nat.coprime_primes hr hs).mpr hrs).pow_left _),
       Nat.totient_prime_pow hr (by decide : 0  <  2),Nat.totient_prime hs,pow_one]
  have hPhi:(u.totient:ℤ)+12=(r:ℤ)*((r:ℤ)-1)*((s:ℤ)-1):=by
    zify [hr.one_le,hs.one_le] at hPhiN
    exact hPhiN
  have hS0:σ 1 s=s+1:=by simpa [Finset.sum_range_succ,add_comm] using (sigma_one_apply_prime_pow (i:=1) hs)
  have hSR:σ 1 (r^2)=r^2+r+1:=by
    rw[sigma_one_apply_prime_pow hr]
    norm_num [Finset.sum_range_succ,pow_succ]
    ring
  have hSigN:σ 1 u+4=(r^2+r+1)*(s+1):=by
    rw[←hsig,hab,isMultiplicative_sigma.map_mul_of_coprime (((Nat.coprime_primes hr hs).mpr hrs).pow_left _),hSR,hS0]
  have hSig:(σ 1 u:ℤ)+4=((r:ℤ)^2+r+1)*((s:ℤ)+1):=by exact_mod_cast hSigN
  have hLe: u.totient*σ 1 u ≤ u^2 := (defect_exact156 hr hs hrs hab hphi hsig).1
  have hCap:=sharp_defect156 hr hs hrs hR hS hab hphi hsig
  zify [hLe] at hCap
  have hA:(u:ℤ) ≤ (r:ℤ)*((u:ℤ)-(u.totient:ℤ)):=by
    have E1:(u:ℤ)=(r:ℤ)^2*s-6:=by omega
    have E2:(u.totient:ℤ)=(r:ℤ)*((r:ℤ)-1)*((s:ℤ)-1)-12:=by omega
    rw[E1,E2]
    nlinarith only[hrZ,mul_nonneg (sq_nonneg (r:ℤ)) (show 0 ≤ (r:ℤ)-1 by omega)]
  have hI:=two_square_split144 hp hq hm hpq hcp hcq hU hE
  dsimp at hI
  have hpZ:2 ≤ (p:ℤ):=by exact_mod_cast hp.two_le
  have hqZ:2 ≤ (q:ℤ):=by exact_mod_cast hq.two_le
  have huZ:0  <  (u:ℤ):=by exact_mod_cast Nat.pos_of_ne_zero hu0
  have hP1:1 ≤ p+q:=by have :=hp.two_le;omega
  have hE_Z:(r:ℤ)*((p:ℤ)+q-1) ≤ (p:ℤ)*q:=by
    zify [hP1] at hGapP
    exact hGapP
  have hBound:=two_square_scale156 hrZ hpZ hqZ huZ (Int.natCast_nonneg _) hA hE_Z hCap hI
  have hP3:1 ≤ p^3+q^3:=by
    have H:0  <  p^3:=pow_pos hp.pos _
    omega
  dsimp
  zify [hP1,hP3,hGapP]
  exact hBound


end Pair78

namespace Pair78

private theorem cofactor_quotient156 {r m B t:ℕ} (hR:4096 ≤ r)
    (hm:m ≠ 0) (he:∀ v ∈ m.primeFactors,m.factorization v=1)
    (hB:B < r) (hk:3 ≤ m.primeFactors.card)
    (hSep:∀ v ∈ m.primeFactors,7*r < v) (ht:t ∈ m.primeFactors):
    B < m / t := by
  let S:=m.primeFactors.erase t
  have H:=product156 hm he
  rw[←Finset.mul_prod_erase _ _ ht] at H
  have hDiv:m / t=∏ v ∈ S,v:=by
    rw[←H,Nat.mul_div_cancel_left _ (Nat.prime_of_mem_primeFactors ht).pos]
  have hCard:2 ≤ S.card:=by
    dsimp[S]
    rw[Finset.card_erase_of_mem ht]
    omega
  have hP: (7*r)^S.card ≤ ∏ v ∈ S,v:=
    Finset.pow_card_le_prod _ _ _ (fun v hv=>(hSep v (Finset.mem_of_mem_erase hv)).le)
  have hPow:(7*r)^2 ≤ (7*r)^S.card:=Nat.pow_le_pow_right (by omega) hCard
  have hZ:B < (7*r)^2:=by
    have H:=Nat.mul_le_mul_right r hR
    nlinarith only[H,hB,hR]
  rw[hDiv]
  exact hZ.trans_le (hPow.trans hP)

/-- The integer slope has no boundary equality: the cofactor quotient
exceeds B and the simple prime is coprime to the beta coefficient. -/
theorem cofactor_strict_slope156 {r p q m B t:ℕ}
    (hV:B < m / t) (ht:t.Prime) (hCP:t.Coprime (beta154 r p q))
    (hP:beta154 r p q*(m / t) ≤ (p*q-r*(p+q-1))*t*(m / t)+B):
    beta154 r p q < (p*q-r*(p+q-1))*t := by
  let b:=beta154 r p q
  let E:=p*q-r*(p+q-1)
  change b < E*t
  have hLE:b ≤ E*t:=by
    by_contra! h
    have H:=Nat.mul_le_mul_right (m / t) (show E*t+1 ≤ b by omega)
    change b*(m / t) ≤ E*t*(m / t)+B at hP
    nlinarith only[H,hP,hV]
  by_contra! h
  have hEq:b=E*t:=by omega
  have hD:t ∣ b:=by rw[hEq];exact dvd_mul_left _ _
  exact (ht.coprime_iff_not_dvd.mp hCP) hD

/-- Combine the strict slope with the sharpened retained repeat
defect. This is more restrictive than dropping the repeated-prime term. -/
theorem joint_prime_bound156 {r p q k t:ℕ}
    (hr:4096 ≤ r) (hp:0 < p) (hq:0 < q)
    (hE:r*(p+q-1) ≤ p*q)
    (hSlope:beta154 r p q < (p*q-r*(p+q-1))*t)
    (hDef:(p*q-r*(p+q-1))^2*(p*q)*r^6+k*(p^3+q^3-1)*r^8 ≤ 
      k*(r^5+3)*(p*q)^3):
    r^6*(r-1)^2*(p*q)^3+k*(p^3+q^3-1)*r^8*t^2  < 
      k*(r^5+3)*(p*q)^3*t^2 := by
  let W:=p*q
  let E:=W-r*(p+q-1)
  let A:=(r-1)*W
  let b:=beta154 r p q
  have hW:0 < W:=Nat.mul_pos hp hq
  have hRel:b=A+E:=by
    have H:=Nat.sub_add_cancel hE
    have hBeta:b+r*(p+q-1)=r*W:=by
      dsimp[b,beta154,W]
      zify [show 1 ≤ p by omega,show 1 ≤ q by omega,show 1 ≤ p+q by omega]
      ring
    have hA':A+W=r*W:=by
      dsimp[A]
      zify [show 1 ≤ r by omega]
      ring
    change E+r*(p+q-1)=W at H
    omega
  have hL:A < E*t:=by change b < E*t at hSlope;omega
  have hSq:A^2 < (E*t)^2:=Nat.pow_lt_pow_left hL (by decide)
  have hScaled:=Nat.mul_lt_mul_of_pos_right hSq (Nat.mul_pos hW (pow_pos (by omega:0 < r) 6))
  have hD:=Nat.mul_le_mul_right (t^2) hDef
  change (E^2*W*r^6+k*(p^3+q^3-1)*r^8)*t^2 ≤ k*(r^5+3)*W^3*t^2 at hD
  change r^6*(r-1)^2*W^3+k*(p^3+q^3-1)*r^8*t^2 < k*(r^5+3)*W^3*t^2
  dsimp[A] at hScaled
  nlinarith only[hScaled,hD]

end Pair78

namespace Pair78

private def Extra156 (u r s p q m B:ℕ):Prop :=
  3 ≤ m.primeFactors.card ∧
  (∀ t ∈ m.primeFactors,7*r < t) ∧
  2*r^4 < m ∧ sigmaCarrier154 r < m ∧
  2*(p*q)^2*r^2 < s ∧ 2*r^6 < s ∧
  r^8*(u^2-u.totient*σ 1 u) ≤ (r^5+3)*u^2 ∧
  (let k:=m.primeFactors.card;
    (p*q-r*(p+q-1))^2*(p*q)*r^6+k*(p^3+q^3-1)*r^8 ≤ 
      k*(r^5+3)*(p*q)^3) ∧
  (∀ t ∈ m.primeFactors,B < m / t ∧ beta154 r p q < (p*q-r*(p+q-1))*t ∧
    r^6*(r-1)^2*(p*q)^3+m.primeFactors.card*(p^3+q^3-1)*r^8*t^2  < 
      m.primeFactors.card*(r^5+3)*(p*q)^3*t^2) ∧
  (m.primeFactors.filter fun t=>t ∣ sigmaCarrier154 r).card ≤ 3 ∧
  m.Coprime (beta154 r p q*m.totient) ∧
  m.gcd (gamma154 r p q*σ 1 m)=m.gcd (sigmaCarrier154 r) ∧
  (∃ t ∈ m.primeFactors,t.Coprime (beta154 r p q*m.totient) ∧
    t.Coprime (gamma154 r p q*σ 1 m))

private def RefinedSector156 (u r s j d:ℕ):Prop :=
  j=1 ∧ d=1 ∧ 4096 ≤ r ∧ r%24=11 ∧ ∃ p q m B:ℕ,
    CloseWitness152 u r p q m B ∧ 250 < B ∧ 4*B < r ∧ 7*p < 16*r ∧
    (∀ l ∈ noRootPrimes152,¬l ∣ B) ∧
    m ≡ ((5*r^2+1) / 6)*((2*r-1)*B^2) [MOD r^2] ∧
    MomentConstraints154 r p q m B ∧ GapConstraints154 r p m B ∧ Extra156 u r s p q m B

theorem refine_close156 {u r s j d:ℕ}
    (hu:u ≠ 0) (hr:r.Prime) (hs:s.Prime) (hrs:r ≠ s)
    (hab:u+6=r^(2*j)*s^d) (hphi:(u+6).totient=u.totient+12)
    (hsig:σ 1 (u+6)=σ 1 u+4) (hc:3 ≤ (u.primeFactors.filter fun t=>Odd (u.factorization t)).card)
    (h:CloseSector152 u r j d):RefinedSector156 u r s j d := by
  obtain ⟨hj,hd,hR,hr24,p,q,m,B,hW,hBig,hQuarter,hSharp,hAvoid,hExact,hMC,hGC⟩:=
    refine_close154 hr hs hrs hab hphi hsig h
  have hCopy:=hW
  have hMcopy:=hMC
  obtain ⟨hp,hq,hrp,hpq,hp6,hq6,hm,hcp,hcq,hU,hE,hB,hB12,hBr,hBd,hGap,hP3,hBM,hLo,hNear,hL,hH,hMod,hK,hDef⟩:=hW
  have hAB:u+6=r^2*s:=by simpa[hj,hd] using hab
  have hE0:r*(p+q-1) ≤ p*q:=by
    have J:=hLo
    zify[hp.one_le,hrp.le] at J
    zify[show 1 ≤ p+q by have:=hp.two_le;omega]
    nlinarith only[J]
  obtain ⟨hP,hS,hCP,hCS,hPhiDiv,hSigDiv,_,_,_,_,_,_,_,_,hEdges2,_,_,_,_,_,_⟩:=hMC
  have hCard:=cofactor_card156 hp.pos hq.pos hm hU hc
  have hBW:B < p*q:=by
    have H:p ≤ p*q:=by simpa using Nat.mul_le_mul_left p hq.one_le
    omega
  have hBounds (t:ℕ)(ht:t ∈ m.primeFactors):=
    cofactor_prime_bound156 hR hp.pos hq.pos hBW hm hE hE0 hP hDef ht
  have hSimple (t:ℕ)(ht:t ∈ m.primeFactors):
      r^3*(r-2)^2 < m.primeFactors.card*(r^2+64)*t^2:=(hBounds t ht).2.2
  have hSep (t:ℕ)(ht:t ∈ m.primeFactors):7*r < t:=
    cofactor_sep156 hR (support64_152 hr hR hK) (hSimple t ht)
  have hMass:=cofactor_mass156 hR hm hE hCard hSep hSimple
  have hC:=sigmaCarrier_bound156 hR
  obtain ⟨hSbound,hSbig⟩:=cofactor_upper_prime156 hR hrp hpq hU hAB hMass
  have hDefNew:=sharp_defect156 hr hs hrs hR hSbig hAB hphi hsig
  have hRet:=two_square_gap156 hu hr hs hrs hR hSbig hAB hphi hsig hp hq hm hpq.ne hcp hcq hU hE hE0
  have hSlope (t:ℕ)(ht:t ∈ m.primeFactors):
      B < m / t ∧ beta154 r p q < (p*q-r*(p+q-1))*t ∧
      r^6*(r-1)^2*(p*q)^3+m.primeFactors.card*(p^3+q^3-1)*r^8*t^2  < 
        m.primeFactors.card*(r^5+3)*(p*q)^3*t^2:=by
    have hV:=cofactor_quotient156 hR hm hE hBr hCard hSep ht
    have hT:B < t:=by have J:=hSep t ht;omega
    have hCp:=(hEdges2 t ht hT).1
    have hStrict:=cofactor_strict_slope156 hV (Nat.prime_of_mem_primeFactors ht) hCp (hBounds t ht).1
    exact ⟨hV,hStrict,joint_prime_bound156 hR hp.pos hq.pos hE0 hStrict hRet⟩
  have hEx:=sigma_exception156 hR hSep
  have hCprime (t:ℕ)(ht:t ∈ m.primeFactors):t.Coprime (beta154 r p q*m.totient):=by
    have hT:B < t:=by have J:=hSep t ht;omega
    obtain ⟨h1,h2⟩:=hEdges2 t ht hT
    exact h1.mul_right h2
  have hCm:m.Coprime (beta154 r p q*m.totient):=by
    have J:Nat.Coprime (∏ t ∈ m.primeFactors,t) (beta154 r p q*m.totient):=
      Nat.Coprime.prod_left (fun t ht=>hCprime t ht)
    simpa only[product156 hm hE] using J
  have hDiv (a:ℕ)(ha:a ∣ m):a ∣ gamma154 r p q*σ 1 m ↔ a ∣ sigmaCarrier154 r:=
    hSigDiv a (dvd_mul_of_dvd_right ha _)
  have hG:m.gcd (gamma154 r p q*σ 1 m)=m.gcd (sigmaCarrier154 r):=by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((hDiv _ (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((hDiv _ (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _))
  have hExists:∃ t ∈ m.primeFactors,¬t ∣ sigmaCarrier154 r:=by
    by_contra! H
    have hPd:(∏ t ∈ m.primeFactors,t) ∣ sigmaCarrier154 r := by
      apply Finset.prod_dvd_of_isRelPrime
      · intro a ha b hb hab
        exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
          (Nat.prime_of_mem_primeFactors hb)).mpr hab)
      · exact H
    rw[product156 hm hE] at hPd
    have J:=Nat.le_of_dvd hC.1 hPd
    omega
  obtain ⟨t,ht,hnD⟩:=hExists
  have hTC:t.Coprime (gamma154 r p q*σ 1 m):=
    (Nat.prime_of_mem_primeFactors ht).coprime_iff_not_dvd.mpr
      (fun H=>hnD ((hDiv t (Nat.dvd_of_mem_primeFactors ht)).mp H))
  have hExtra:Extra156 u r s p q m B:=
    ⟨hCard,hSep,hMass,by omega,hSbound,hSbig,hDefNew,hRet,hSlope,hEx,hCm,hG,⟨t,ht,hCprime t ht,hTC⟩⟩
  exact ⟨hj,hd,hR,hr24,p,q,m,B,hCopy,hBig,hQuarter,hSharp,hAvoid,hExact,hMcopy,hGC,hExtra⟩

end Pair78

namespace Pair78

private theorem defect_extra_bound158 {r s:ℕ} (hR:4096 ≤ r) (hS2:4*r^2 ≤ s):
    defectExtra156 r s ≤ 5*r^5*s := by
  have hR2:4096*r ≤ r^2:=by
    have H:=Nat.mul_le_mul_right r hR
    nlinarith only[H]
  have hR3:4096*r^2 ≤ r^3:=by
    have H:=Nat.mul_le_mul_right (r^2) hR
    nlinarith only[H]
  have hS32:32 ≤ s:=by nlinarith only[hR2,hS2,hR]
  have A:=Nat.mul_le_mul_right (r^5) hS2
  have B:=Nat.mul_le_mul_right (r^5) hS32
  have C:=Nat.mul_le_mul_right (r^4*s) (show 32 ≤ r by omega)
  have D:=Nat.mul_le_mul_right (r^4) (show 240 ≤ r*s by
    have H:=Nat.mul_le_mul_right s (show 4096 ≤ r by omega)
    nlinarith only[H,hS32])
  have E:=Nat.mul_le_mul_right (r^3*s) (show 192 ≤ r^2 by nlinarith only[hR2,hR])
  have F:=Nat.mul_le_mul_right (r^2*s) (show 192 ≤ r^3 by nlinarith only[hR2,hR3,hR])
  unfold defectExtra156
  nlinarith only[A,B,C,D,E,F]

theorem bootstrap_defect158 {u r s:ℕ} (hr:r.Prime) (hs:s.Prime) (hrs:r ≠ s)
    (hR:4096 ≤ r) (hS:4*r^2 < s)
    (hab:u+6=r^2*s) (hphi:(u+6).totient=u.totient+12) (hsig:σ 1 (u+6)=σ 1 u+4):
    r^4*(u^2-u.totient*σ 1 u) ≤ (r+2)*u^2 := by
  have hExtra:=defect_extra_bound158 hR hS.le
  have hId:=(defect_exact156 hr hs hrs hab hphi hsig).2
  let D:=u^2-u.totient*σ 1 u
  change r^3*D+36=u^2+defectExtra156 r s at hId
  have hR2:4096*r ≤ r^2:=by
    have H:=Nat.mul_le_mul_right r hR
    nlinarith only[H]
  have hUs:120 ≤ r^2*s:=by
    have H:=Nat.mul_le_mul_right s hR2
    have J:=Nat.mul_le_mul_left r (show 1 ≤ s by omega)
    nlinarith only[H,J,hR]
  have hU:19*r^2*s ≤ 20*u:=by nlinarith only[hUs,hab]
  have hU2:=Nat.pow_le_pow_left hU 2
  have hsI:=Nat.mul_lt_mul_of_pos_right hS (Nat.mul_pos (pow_pos hr.pos 4) hs.pos)
  have hB:=Nat.mul_le_mul_right r hExtra
  have hScale:=Nat.mul_le_mul_left 2 hU2
  have hMass: 5*r^6*s ≤ 2*u^2:=by
    nlinarith only[hsI,hScale]
  have hI:=congrArg (fun x:ℕ=>r*x) hId
  change r^4*D ≤ (r+2)*u^2
  nlinarith only[hB,hMass,hI,Nat.zero_le (36*r)]

private theorem two_square_scale158 {r p q U A D k:ℤ}
    (hr:11 ≤ r) (hp:2 ≤ p) (hq:2 ≤ q) (hU:0  <  U)
    (hk:0 ≤ k) (hA:U ≤ r*A) (hE:r*(p+q-1) ≤ p*q)
    (hCap:r^4*D ≤ (r+2)*U^2)
    (hI:p*q*(p*q*A-(p+q-1)*U)^2 ≤ 
      k*((p*q)^3*D-(p^3+q^3-1)*U^2)):
    (p*q-r*(p+q-1))^2*(p*q)*r^2+k*(p^3+q^3-1)*r^4 ≤ 
      k*(r+2)*(p*q)^3 := by
  let E:=p*q-r*(p+q-1)
  let X:=p*q*A-(p+q-1)*U
  have hR:0 ≤ E*U:=mul_nonneg (sub_nonneg.mpr hE) hU.le
  have hX:E*U ≤ r*X:=by
    dsimp[E,X]
    nlinarith only[mul_le_mul_of_nonneg_left hA (show 0 ≤ p*q by positivity)]
  have hX2:(E*U)^2 ≤ (r*X)^2:=by
    nlinarith only[mul_nonneg (show 0 ≤ r*X-E*U by omega) (show 0 ≤ r*X+E*U by omega)]
  change p*q*X^2 ≤ _ at hI
  have hS1:=mul_le_mul_of_nonneg_right hX2 (show 0 ≤ p*q by positivity)
  have hS2:=mul_le_mul_of_nonneg_right hI (sq_nonneg r)
  have hS3:E^2*(p*q)*U^2 ≤ k*r^2*((p*q)^3*D-(p^3+q^3-1)*U^2):=by
    nlinarith only[hS1,hS2]
  have hS4:=mul_le_mul_of_nonneg_right hS3 (show 0 ≤ r^4 by positivity)
  have hS5:=mul_le_mul_of_nonneg_right hCap (show 0 ≤ k*r^2*(p*q)^3 by positivity)
  have hS6:(E^2*(p*q)*r^2+k*(p^3+q^3-1)*r^4)*(r^2*U^2) ≤ 
      (k*(r+2)*(p*q)^3)*(r^2*U^2):=by nlinarith only[hS4,hS5]
  exact le_of_mul_le_mul_right hS6 (show 0  <  r^2*U^2 by positivity)

theorem two_square_gap158 {u r s p q m:ℕ} (hu0:u ≠ 0)
    (hr:r.Prime) (hs:s.Prime) (hrs:r ≠ s) (hR:4096 ≤ r)
    (hS:4*r^2 < s)
    (hab:u+6=r^2*s) (hphi:(u+6).totient=u.totient+12)
    (hsig:σ 1 (u+6)=σ 1 u+4)
    (hp:p.Prime) (hq:q.Prime) (hm:m ≠ 0) (hpq:p ≠ q)
    (hcp:p.Coprime m) (hcq:q.Coprime m)
    (hU:u=p^2*q^2*m) (hE:∀ t ∈ m.primeFactors,m.factorization t=1)
    (hGapP:r*(p+q-1) ≤ p*q):
    let k:=m.primeFactors.card
    (p*q-r*(p+q-1))^2*(p*q)*r^2+k*(p^3+q^3-1)*r^4 ≤ 
      k*(r+2)*(p*q)^3 := by
  have hrZ:11 ≤ (r:ℤ):=by exact_mod_cast (show 11 ≤ r by omega)
  have hUZ:(u:ℤ)+6=(r:ℤ)^2*s:=by exact_mod_cast hab
  have hPhiN:u.totient+12=r*(r-1)*(s-1):=by
    rw[←hphi,hab,Nat.totient_mul (((Nat.coprime_primes hr hs).mpr hrs).pow_left _),
       Nat.totient_prime_pow hr (by decide : 0  <  2),Nat.totient_prime hs,pow_one]
  have hPhi:(u.totient:ℤ)+12=(r:ℤ)*((r:ℤ)-1)*((s:ℤ)-1):=by
    zify [hr.one_le,hs.one_le] at hPhiN
    exact hPhiN
  have hS0:σ 1 s=s+1:=by simpa [Finset.sum_range_succ,add_comm] using (sigma_one_apply_prime_pow (i:=1) hs)
  have hSR:σ 1 (r^2)=r^2+r+1:=by
    rw[sigma_one_apply_prime_pow hr]
    norm_num [Finset.sum_range_succ,pow_succ]
    ring
  have hSigN:σ 1 u+4=(r^2+r+1)*(s+1):=by
    rw[←hsig,hab,isMultiplicative_sigma.map_mul_of_coprime (((Nat.coprime_primes hr hs).mpr hrs).pow_left _),hSR,hS0]
  have hSig:(σ 1 u:ℤ)+4=((r:ℤ)^2+r+1)*((s:ℤ)+1):=by exact_mod_cast hSigN
  have hLe: u.totient*σ 1 u ≤ u^2 := (defect_exact156 hr hs hrs hab hphi hsig).1
  have hCap:=bootstrap_defect158 hr hs hrs hR hS hab hphi hsig
  zify [hLe] at hCap
  have hA:(u:ℤ) ≤ (r:ℤ)*((u:ℤ)-(u.totient:ℤ)):=by
    have E1:(u:ℤ)=(r:ℤ)^2*s-6:=by omega
    have E2:(u.totient:ℤ)=(r:ℤ)*((r:ℤ)-1)*((s:ℤ)-1)-12:=by omega
    rw[E1,E2]
    nlinarith only[hrZ,mul_nonneg (sq_nonneg (r:ℤ)) (show 0 ≤ (r:ℤ)-1 by omega)]
  have hI:=two_square_split144 hp hq hm hpq hcp hcq hU hE
  dsimp at hI
  have hpZ:2 ≤ (p:ℤ):=by exact_mod_cast hp.two_le
  have hqZ:2 ≤ (q:ℤ):=by exact_mod_cast hq.two_le
  have huZ:0  <  (u:ℤ):=by exact_mod_cast Nat.pos_of_ne_zero hu0
  have hP1:1 ≤ p+q:=by have :=hp.two_le;omega
  have hE_Z:(r:ℤ)*((p:ℤ)+q-1) ≤ (p:ℤ)*q:=by
    zify [hP1] at hGapP
    exact hGapP
  have hBound:=two_square_scale158 hrZ hpZ hqZ huZ (Int.natCast_nonneg _) hA hE_Z hCap hI
  have hP3:1 ≤ p^3+q^3:=by
    have H:0  <  p^3:=pow_pos hp.pos _
    omega
  dsimp
  zify [hP1,hP3,hGapP]
  exact hBound


end Pair78

namespace Pair78

theorem cofactor_prime_bound158 {r p q m B t:ℕ}
    (hR:4096 ≤ r) (hp:0 < p) (hq:0 < q) (hBW:B < p*q)
    (hm:m ≠ 0) (he:∀ v ∈ m.primeFactors,m.factorization v=1)
    (hE:r*(p+q-1) ≤ p*q)
    (hP:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hDef:(p*q-r*(p+q-1))^2*(p*q)*r^2 ≤ m.primeFactors.card*(r+2)*(p*q)^3)
    (ht:t ∈ m.primeFactors):
    beta154 r p q*(m / t) ≤ (p*q-r*(p+q-1))*t*(m / t)+B ∧
      beta154 r p q ≤ (p*q-r*(p+q-1))*t+B ∧
      r^2*(r-2)^2  <  m.primeFactors.card*(r+2)*t^2 := by
  let W:=p*q
  let E:=W-r*(p+q-1)
  let A:=(r-1)*W
  let b:=beta154 r p q
  let k:=m.primeFactors.card
  have hW:0 < W:=Nat.mul_pos hp hq
  have hM:0 < m:=Nat.pos_of_ne_zero hm
  have hT:0 < t:=(Nat.prime_of_mem_primeFactors ht).pos
  have hA:0 < A:=Nat.mul_pos (by omega) hW
  have hRel:b=A+E:=by
    have H:=Nat.sub_add_cancel hE
    have hBeta:b+r*(p+q-1)=r*W:=by
      dsimp[b,beta154,W]
      zify [show 1 ≤ p by omega,show 1 ≤ q by omega,show 1 ≤ p+q by omega]
      ring
    have hA':A+W=r*W:=by
      dsimp[A]
      zify [show 1 ≤ r by omega]
      ring
    change E+r*(p+q-1)=W at H
    omega
  -- Use the squarefree product bound in the exact first moment.
  have hTph:=prime_totient156 hm he ht
  change A*m=b*m.totient+B at hP
  have H1:=Nat.mul_le_mul_left b hTph
  have H2:=congrArg (fun x:ℕ=>t*x) hP
  have H3: t-1+1=t:=Nat.sub_add_cancel (by omega)
  have H4:=congrArg (fun x:ℕ=>b*m*x) H3
  have H5:=congrArg (fun x:ℕ=>t*m*x) hRel
  have E1:b*m ≤ E*t*m+t*B:=by
    nlinarith only[H1,H2,H4,H5]
  obtain ⟨v,hv⟩:=Nat.dvd_of_mem_primeFactors ht
  have hv0:0 < v:=by
    by_contra! h
    have E:v=0:=by omega
    rw[E,mul_zero] at hv
    exact hm hv
  have hBV:t*(b*v) ≤ t*(E*t*v+B):=by rw[hv] at E1;nlinarith only[E1]
  have hBV':b*v ≤ E*t*v+B:=Nat.le_of_mul_le_mul_left hBV hT
  have h1:b ≤ E*t+B:=by
    by_contra! h
    have hX:=Nat.mul_lt_mul_of_pos_right h hv0
    have hY:B ≤ B*v:=by simpa using Nat.mul_le_mul_left B (show 1 ≤ v by omega)
    nlinarith only[hBV',hX,hY]
  change B < W at hBW
  have hA2:(r-2)*W+W=A:=by
    dsimp[A]
    have H: r-2+1=r-1:=by omega
    calc
      (r-2)*W+W=(r-2+1)*W:=by ring
      _=(r-1)*W:=by rw[H]
  have hL0:(r-2)*W < E*t:=by omega
  have hSq:((r-2)*W)^2  <  (E*t)^2:=Nat.pow_lt_pow_left hL0 (by decide)
  have hL:=Nat.mul_lt_mul_of_pos_right hSq (Nat.mul_pos hW (pow_pos (by omega:0 < r) 2))
  have hD:=Nat.mul_le_mul_right (t^2) hDef
  have hI: W^3*(r^2*(r-2)^2) < W^3*(k*(r+2)*t^2):=by
    change E^2*W*r^2*t^2 ≤ k*(r+2)*W^3*t^2 at hD
    nlinarith only[hL,hD]
  have hDiv:m / t=v:=by rw[hv,Nat.mul_div_cancel_left _ hT]
  exact ⟨by simpa only[hDiv] using hBV',h1,Nat.lt_of_mul_lt_mul_left hI⟩
theorem cofactor_sep158 {r k t:ℕ} (hR:4096 ≤ r) (hK:64*k < r)
    (hD:r^2*(r-2)^2 < k*(r+2)*t^2):7*r < t := by
  have hR2:4096*r ≤ r^2:=by
    have H:=Nat.mul_le_mul_right r hR
    nlinarith only[H]
  have hPoly:49*r*(r+2) ≤ 64*(r-2)^2:=by
    nlinarith only[r2square156 hR,hR2,hR]
  by_contra! hT
  have hTS:=Nat.pow_le_pow_left hT 2
  have h1:=Nat.mul_le_mul_right (64*(r+2)*t^2) hK.le
  have h2:=Nat.mul_le_mul_left (r*(r+2)) hTS
  have h3:=Nat.mul_le_mul_left (r^2) hPoly
  have h4:=Nat.mul_lt_mul_of_pos_left hD (by decide:0 < 64)
  nlinarith only[h1,h2,h3,h4]

private theorem cofactor_three158 {r t:ℕ} (hR:4096 ≤ r)
    (hD:r^2*(r-2)^2 < 3*(r+2)*t^2):r^3 < 4*t^2 := by
  have hR2:4096*r ≤ r^2:=by
    have H:=Nat.mul_le_mul_right r hR
    nlinarith only[H]
  have hPoly:3*r*(r+2) ≤ 4*(r-2)^2:=by
    nlinarith only[r2square156 hR,hR2,hR]
  by_contra! h
  have h1:=Nat.mul_le_mul_right ((r-2)^2) h
  have h2:=Nat.mul_le_mul_right (t^2) hPoly
  have h3:=Nat.mul_lt_mul_of_pos_left hD (by omega:0<r)
  nlinarith only[h3,h1,h2]

theorem cofactor_mass158 {r m:ℕ} (hR:4096 ≤ r) (hm:m ≠ 0)
    (he:∀ t ∈ m.primeFactors,m.factorization t=1)
    (hk:3 ≤ m.primeFactors.card)
    (hSep:∀ t ∈ m.primeFactors,7*r < t)
    (hD:∀ t ∈ m.primeFactors,r^2*(r-2)^2 < m.primeFactors.card*(r+2)*t^2):
    2*r^4 < m := by
  let k:=m.primeFactors.card
  have hM:=product156 hm he
  by_cases h4:4 ≤ k
  · have H0: (7*r)^k ≤ ∏ t ∈ m.primeFactors,t:=
      Finset.pow_card_le_prod _ _ _ (fun t ht=>(hSep t ht).le)
    rw[hM] at H0
    have H1:(7*r)^4 ≤ (7*r)^k:=Nat.pow_le_pow_right (by omega) h4
    have H2:2*r^4 < (7*r)^4:=by
      have J:0 < r^4:=pow_pos (by omega) _
      nlinarith only[J]
    exact H2.trans_le (H1.trans H0)
  · have h3:k=3:=by dsimp[k] at *;omega
    have HP:∀ t ∈ m.primeFactors,r^3 ≤ 4*t^2:=by
      intro t ht
      have D:=hD t ht
      change r^2*(r-2)^2 < k*(r+2)*t^2 at D
      rw[h3] at D
      exact (cofactor_three158 hR D).le
    have H: (∏ t ∈ m.primeFactors,r^3) ≤ ∏ t ∈ m.primeFactors,4*t^2:=
      Finset.prod_le_prod' HP
    rw[Finset.prod_const,Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_pow,hM] at H
    change (r^3)^k ≤ 4^k*m^2 at H
    rw[h3] at H
    have hR8:256*r^8 < r^9:=by
      have I:=Nat.mul_lt_mul_of_pos_right (show 256 < r by omega) (pow_pos (by omega:0 < r) 8)
      nlinarith only[I]
    by_contra! h
    have J:=Nat.pow_le_pow_left h 2
    nlinarith only[H,hR8,J]


end Pair78

namespace Pair78

private theorem cofactor_size158 {m:ℕ} (hm:m ≠ 0)
    (he:∀ t ∈ m.primeFactors,m.factorization t=1) (hk:3 ≤ m.primeFactors.card):
    8 ≤ m := by
  have H:2^m.primeFactors.card ≤ ∏ t ∈ m.primeFactors,t:=
    Finset.pow_card_le_prod _ _ _ (fun t ht=>(Nat.prime_of_mem_primeFactors ht).two_le)
  rw[product156 hm he] at H
  exact ((Nat.pow_le_pow_right (by decide:0  <  2) hk).trans H)

private theorem carrier_bound158 {r:ℕ} (hR:4096 ≤ r):
    0  <  carrier152 r ∧ carrier152 r  <  r^3 := by
  unfold carrier152
  constructor
  · omega
  · have H:4096*r ≤ r^2:=by
      have E:=Nat.mul_le_mul_right r hR
      nlinarith only[E]
    zify[show 1 ≤ r by omega] at *
    nlinarith only[H,hR]

/-- Recover W|A and the exact positive quotient from the original
two-square shape, without a near-gap assumption. -/
theorem broad_carrier158 {u r s p q m:ℕ} (hr:r.Prime) (hs:s.Prime) (hrs:r ≠ s)
    (hR:4096 ≤ r) (hp:p.Prime) (hq:q.Prime) (hrp:r  <  p) (hpq:p  <  q)
    (hm:1  <  m) (hcp:p.Coprime m) (hcq:q.Coprime m)
    (hU:u=p^2*q^2*m) (hab:u+6=r^2*s) (hphi:(u+6).totient=u.totient+12)
    (hsig:σ 1 (u+6)=σ 1 u+4):
    ∃ B:ℕ,0  <  B ∧ B  <  r ∧ B*(p*q)=carrier152 r ∧ r*(p+q-1)  <  p*q ∧
      (r-1)*(p*q)*m=beta154 r p q*m.totient+B ∧
      gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r := by
  let W:=p*q
  have hW:0  <  W:=Nat.mul_pos hp.pos hq.pos
  have hW2:r^2  <  W:=by
    have I:=Nat.mul_lt_mul_of_pos_right hrp hr.pos
    have J:=Nat.mul_le_mul_left p (show r ≤ q by omega)
    dsimp[W];nlinarith only[I,J]
  have hUW:u=W^2*m:=by rw[hU];dsimp[W];ring
  have hPQ:Nat.Coprime (p^2) (q^2):=(((Nat.coprime_primes hp hq).mpr hpq.ne).pow_left 2).pow_right 2
  have hCM:Nat.Coprime (p^2*q^2) m:=Nat.Coprime.mul_left (hcp.pow_left _) (hcq.pow_left _)
  have hPh:u.totient=W*(p-1)*(q-1)*m.totient:=by
    rw[hU,Nat.totient_mul hCM,Nat.totient_mul hPQ,
      Nat.totient_prime_pow hp (by decide:0  <  2),Nat.totient_prime_pow hq (by decide:0  <  2)]
    dsimp[W];ring
  have hPhiN:u.totient+12=r*(r-1)*(s-1):=by
    rw[←hphi,hab,Nat.totient_mul (((Nat.coprime_primes hr hs).mpr hrs).pow_left _),
       Nat.totient_prime_pow hr (by decide:0  <  2),Nat.totient_prime hs,pow_one]
  have hUZ:(u:ℤ)+6=(r:ℤ)^2*s:=by exact_mod_cast hab
  have hPhi:(u.totient:ℤ)+12=(r:ℤ)*((r:ℤ)-1)*((s:ℤ)-1):=by
    zify[hr.one_le,hs.one_le] at hPhiN
    exact hPhiN
  have hId:r*u.totient+carrier152 r=(r-1)*u:=by
    have hUZ':(u:ℤ)=(r:ℤ)^2*s-6:=by omega
    have hPhi':(u.totient:ℤ)=(r:ℤ)*((r:ℤ)-1)*((s:ℤ)-1)-12:=by omega
    dsimp[carrier152]
    zify[hr.one_le]
    rw[hUZ',hPhi']
    ring
  have hDU:W ∣ (r-1)*u:=by
    rw[hUW,pow_two]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have hDP:W ∣ r*u.totient:=by rw[hPh];exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
  have hDiv:W ∣ carrier152 r:=by
    have J:=Nat.dvd_sub hDU hDP
    rw[←hId,Nat.add_sub_cancel_left] at J
    exact J
  let B:=carrier152 r / W
  have hBM:B*W=carrier152 r:=Nat.div_mul_cancel hDiv
  have hCar:=carrier_bound158 hR
  have hB:0  <  B:=Nat.pos_of_ne_zero (fun h=>by
    rw[h,zero_mul] at hBM
    exact (Nat.ne_of_gt hCar.1) hBM.symm)
  have hBr:B  <  r:=by
    by_contra! h
    have J:=Nat.mul_le_mul h hW2.le
    nlinarith only[J,hBM,hCar.2]
  obtain ⟨hP,hS⟩:=moments154 hr hs hrs hp hq hpq.ne hcp hcq hU hab hphi hsig hBM
  let A:=(r-1)*W
  let beta:=beta154 r p q
  have hBeta:r ≤ beta:=by
    have J:1 ≤ (p-1)*(q-1):=Nat.mul_pos (by have:=hp.two_le;omega) (by have:=hq.two_le;omega)
    have I:=Nat.mul_le_mul_left r J
    dsimp[beta,beta154]
    nlinarith only[I]
  have hAp: A  <  beta:=by
    have hT:=Nat.totient_lt m hm
    have I:=Nat.mul_le_mul_left beta (show m.totient+1 ≤ m by omega)
    change A*m=beta*m.totient+B at hP
    have J:A*m  <  beta*m:=by nlinarith only[I,hP,hBeta,hBr]
    exact Nat.lt_of_mul_lt_mul_right J
  have hBetaId:beta+r*(p+q-1)=r*W:=by
    dsimp[beta,beta154,W]
    zify[hp.one_le,hq.one_le,show 1 ≤ p+q by have:=hp.one_le;omega]
    ring
  have hAid:A+W=r*W:=by dsimp[A];zify[hr.one_le];ring
  have hSlope:r*(p+q-1)  <  W:=by omega
  exact ⟨B,hB,hBr,hBM,hSlope,hP,hS⟩

private def dyadicCarrier158 (r:ℕ):ℕ:=r^4+4*r^2+7*r+6

/-- The dyadic support cap is derived here directly from the two
cofactor moment equations. No external classification is assumed. -/
theorem dyadic_cap158 {r p q m B:ℕ} (hr:Odd r) (hp:Odd p) (hq:Odd q)
    (hR:1 ≤ r) (hm:m ≠ 0) (hOdd:Odd m) (he:∀ t ∈ m.primeFactors,m.factorization t=1)
    (hBM:B*(p*q)=carrier152 r)
    (hP:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hS:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r):
    2^m.primeFactors.card ∣ dyadicCarrier158 r := by
  let k:=m.primeFactors.card
  let W:=p*q
  let D:=r^2+r+1
  let C:=dyadicCarrier158 r
  obtain ⟨hPh,hSig⟩:=squarefree_moments154 hm he
  have hTO (t:ℕ)(ht:t ∈ m.primeFactors):Odd t:=hOdd.of_dvd_nat (Nat.dvd_of_mem_primeFactors ht)
  have hPhi:2^k ∣ m.totient:=by
    rw[hPh]
    have J:=Finset.prod_dvd_prod_of_dvd (fun _=>2) (fun t:ℕ=>t-1)
      (fun t ht=>by have E:=Nat.odd_iff.mp (hTO t ht);omega)
    simpa only[Finset.prod_const,k] using J
  have hSigD:2^k ∣ σ 1 m:=by
    rw[hSig]
    have J:=Finset.prod_dvd_prod_of_dvd (fun _=>2) (fun t:ℕ=>t+1)
      (fun t ht=>by have E:=Nat.odd_iff.mp (hTO t ht);omega)
    simpa only[Finset.prod_const,k] using J
  have hR2:2 ∣ r-1:=by have J:=Nat.odd_iff.mp hr;omega
  have hp2:2 ∣ p-1:=by have J:=Nat.odd_iff.mp hp;omega
  have hB2:2 ∣ beta154 r p q:=by
    unfold beta154
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp2 _) _
  have hLeft:2*2^k ∣ (r-1)*(gamma154 r p q*σ 1 m):=
    Nat.mul_dvd_mul hR2 (dvd_mul_of_dvd_right hSigD _)
  have hRight:2*2^k ∣ D*W*beta154 r p q*m.totient:=by
    have E:=Nat.mul_dvd_mul hB2 hPhi
    simpa only[mul_assoc] using (dvd_mul_of_dvd_right E (D*W))
  have hConst:(r-1)*sigmaCarrier154 r+D*carrier152 r=2*r*C:=by
    dsimp[D,C,dyadicCarrier158,sigmaCarrier154,carrier152]
    zify[hR]
    ring
  have hId:(r-1)*(gamma154 r p q*σ 1 m)=D*W*beta154 r p q*m.totient+2*r*C:=by
    change (r-1)*W*m=beta154 r p q*m.totient+B at hP
    change gamma154 r p q*σ 1 m=D*W^2*m+sigmaCarrier154 r at hS
    change B*W=carrier152 r at hBM
    have I:=congrArg (fun x:ℕ=>D*W*x) hP
    have J:=congrArg (fun x:ℕ=>(r-1)*x) hS
    have K:=congrArg (fun x:ℕ=>D*x) hBM
    nlinarith only[I,J,K,hConst]
  have hDv:2*2^k ∣ 2*(r*C):=by
    have Z:=Nat.dvd_sub hLeft hRight
    rw[hId,Nat.add_sub_cancel_left] at Z
    simpa only[mul_assoc] using Z
  have hRC:2^k ∣ r*C:=(Nat.mul_dvd_mul_iff_left (by decide:0  <  2)).mp hDv
  have hCp:(2^k).Coprime r:=hr.coprime_two_left.pow_left _
  exact hCp.dvd_of_dvd_mul_left hRC

theorem dyadic_log158 {r k:ℕ} (hR:4096 ≤ r) (hD:2^k ∣ dyadicCarrier158 r):
    k  <  4*Nat.clog 2 r+2 := by
  have hF0:0  <  dyadicCarrier158 r:=by unfold dyadicCarrier158;omega
  have hF:dyadicCarrier158 r  <  4*r^4:=by
    have R1:=Nat.mul_le_mul_right r hR
    have R2:=Nat.mul_le_mul_right (r^2) hR
    have R3:=Nat.mul_le_mul_right (r^3) hR
    unfold dyadicCarrier158
    nlinarith only[R1,R2,R3,hR]
  have hQ:=Nat.le_pow_clog (by decide:1  <  2) r
  have hQ4:=Nat.pow_le_pow_left hQ 4
  have hQ42:=Nat.mul_le_mul_left 4 hQ4
  have hPow:4*(2^Nat.clog 2 r)^4=2^(4*Nat.clog 2 r+2):=by
    rw[←pow_mul,show Nat.clog 2 r*4=4*Nat.clog 2 r by omega,pow_add]
    norm_num
    ring
  apply (Nat.pow_lt_pow_iff_right (by decide:1  <  2)).mp
  exact (Nat.le_of_dvd hF0 hD).trans_lt (hF.trans_le (hQ42.trans_eq hPow))

/-- The old cubic-sized upper prime condition follows immediately
from the actual shape and odd-support count. -/
theorem bootstrap_upper158 {u r s p q m:ℕ} (hR:4096 ≤ r)
    (hrp:r  <  p) (hpq:p  <  q) (hU:u=p^2*q^2*m) (hab:u+6=r^2*s) (hm:8 ≤ m):
    4*r^2  <  s := by
  let W:=p*q
  have hW:r^2  <  W:=by
    have I:=Nat.mul_lt_mul_of_pos_right hrp (by omega:0  <  r)
    have J:=Nat.mul_le_mul_left p (show r ≤ q by omega)
    dsimp[W];nlinarith only[I,J]
  have hUW:u=W^2*m:=by rw[hU];dsimp[W];ring
  have I:=Nat.mul_le_mul (Nat.pow_le_pow_left hW.le 2) hm
  have J:r^2*(4*r^2)  <  r^2*s:=by nlinarith only[I,hUW,hab]
  exact Nat.lt_of_mul_lt_mul_left J

end Pair78

namespace Pair78

/-- Under the broad moment constraints the exact common factor of u
and its totient is the repeated-prime radical. Its common factor with
sigma is exactly the part of the cofactor dividing the sigma carrier. -/
theorem exact_gcd158 {u r s p q m:ℕ} (hr:r.Prime) (hR:4096 ≤ r)
    (hp:p.Prime) (hq:q.Prime) (hpq:p ≠ q) (hcp:p.Coprime m) (hcq:q.Coprime m)
    (hU:u=p^2*q^2*m) (hab:u+6=r^2*s)
    (hCP:(p*q).Coprime (beta154 r p q*m.totient))
    (hCm:m.Coprime (beta154 r p q*m.totient))
    (hCS:((p*q)^2).Coprime (gamma154 r p q*σ 1 m))
    (hS:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r):
    u.gcd u.totient=p*q ∧ u.gcd (σ 1 u)=m.gcd (sigmaCarrier154 r) := by
  let W:=p*q
  let V:=(p-1)*(q-1)*m.totient
  let G:=(p^2+p+1)*(q^2+q+1)
  have hUW:u=W^2*m:=by rw[hU];dsimp[W];ring
  have hPQ:Nat.Coprime (p^2) (q^2):=(((Nat.coprime_primes hp hq).mpr hpq).pow_left 2).pow_right 2
  have hCM:Nat.Coprime (p^2*q^2) m:=Nat.Coprime.mul_left (hcp.pow_left _) (hcq.pow_left _)
  have hPhi:u.totient=W*V:=by
    rw[hU,Nat.totient_mul hCM,Nat.totient_mul hPQ,
      Nat.totient_prime_pow hp (by decide:0  <  2),Nat.totient_prime_pow hq (by decide:0  <  2)]
    dsimp[W,V];ring
  have hS0 (t:ℕ)(ht:t.Prime):σ 1 (t^2)=t^2+t+1:=by
    rw[sigma_one_apply_prime_pow ht]
    norm_num[Finset.sum_range_succ,pow_succ]
    ring
  have hSigma:σ 1 u=G*σ 1 m:=by
    rw[hU,isMultiplicative_sigma.map_mul_of_coprime hCM,isMultiplicative_sigma.map_mul_of_coprime hPQ,
      hS0 p hp,hS0 q hq]
  have hVdiv:V ∣ beta154 r p q*m.totient:=⟨r,by unfold beta154;dsimp[V];ring⟩
  have hWC:W.Coprime V:=hCP.coprime_dvd_right hVdiv
  have hMC:m.Coprime V:=hCm.coprime_dvd_right hVdiv
  have hBoth:Nat.Coprime (W*m) V:=hWC.mul_left hMC
  have hPhiG:u.gcd u.totient=W:=by
    rw[hPhi,hUW,show W^2*m=W*(W*m) by ring,Nat.gcd_mul_left,hBoth.gcd_eq_one,mul_one]
  have hRcop:r.Coprime m:=by
    apply hr.coprime_iff_not_dvd.mpr
    intro H
    have H1:r ∣ u:=by rw[hU];exact dvd_mul_of_dvd_right H _
    have H2:r ∣ u+6:=by rw[hab,pow_two];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have H3:r ∣ 6:=by simpa using Nat.dvd_sub H2 H1
    have J:=Nat.le_of_dvd (by decide:0  <  6) H3
    omega
  have hSigEq:gamma154 r p q*σ 1 m=r^2*σ 1 u:=by
    rw[hSigma]
    dsimp[gamma154,G];ring
  have hSigD:σ 1 u ∣ gamma154 r p q*σ 1 m:=by rw[hSigEq];exact dvd_mul_left _ _
  have hWsig:((W)^2).Coprime (σ 1 u):=hCS.coprime_dvd_right hSigD
  have h1 (l:ℕ)(hl:l ∣ u)(hSig:l ∣ σ 1 u):l ∣ m ∧ l ∣ sigmaCarrier154 r := by
    have cp:l.Coprime (W^2):=(hWsig.coprime_dvd_right hSig).symm
    rw[hUW] at hl
    have hm':l ∣ m:=cp.dvd_of_dvd_mul_left hl
    have J:l ∣ gamma154 r p q*σ 1 m:=hSig.trans hSigD
    exact ⟨hm',(sigma_divisor154 hS hl).mp J⟩
  have h2 (l:ℕ)(hl:l ∣ m)(hc:l ∣ sigmaCarrier154 r):l ∣ u ∧ l ∣ σ 1 u := by
    have H:l ∣ W^2*m:=dvd_mul_of_dvd_right hl _
    have J: l ∣ gamma154 r p q*σ 1 m:=(sigma_divisor154 hS H).mpr hc
    have cp:l.Coprime (r^2):=((hRcop.pow_left 2).coprime_dvd_right hl).symm
    rw[hSigEq] at J
    exact ⟨by rw[hUW];exact H,cp.dvd_of_dvd_mul_left J⟩
  refine ⟨hPhiG,?_⟩
  apply Nat.dvd_antisymm
  · obtain ⟨hL,hR'⟩:=h1 _ (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    exact Nat.dvd_gcd hL hR'
  · obtain ⟨hL,hR'⟩:=h2 _ (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    exact Nat.dvd_gcd hL hR'

/-- The prior close inequality forces every simple prime strictly
above both repeated primes, not merely above the upper repeated base. -/
theorem close_order158 {r p q m t:ℕ} (hrp:r  <  p) (hpq:p  <  q)
    (hq:q.Prime) (hcq:q.Coprime m) (ht:t ∈ m.primeFactors)
    (hLo:r*(p-1)  <  (p-r)*q) (hHi:(p-r)*q  <  2*r*(p-1))
    (hSlope:beta154 r p q  <  (p*q-r*(p+q-1))*t):
    q  <  t := by
  let E:=p*q-r*(p+q-1)
  have hSub:p-r+r=p:=Nat.sub_add_cancel hrp.le
  have hQprod:=congrArg (fun x:ℕ=>x*q) hSub
  have hEq:p-1+q=p+q-1:=by omega
  have hReq:=congrArg (fun x:ℕ=>r*x) hEq
  have hE0:r*(p+q-1) ≤ p*q:=by nlinarith only[hLo,hQprod,hReq]
  have hAdd:E+r*(p+q-1)=p*q:=Nat.sub_add_cancel hE0
  have hE:E+r*(p-1)=(p-r)*q:=by nlinarith only[hAdd,hQprod,hReq]
  have hEHi:E  <  r*(p-1):=by nlinarith only[hE,hHi]
  have hQ:q ≤ t:=by
    by_contra! h
    have H:=Nat.mul_lt_mul_of_pos_right hEHi (by have:=hq.two_le;omega:0  <  q-1)
    have I:=Nat.mul_le_mul_left E (show t ≤ q-1 by omega)
    dsimp[beta154] at hSlope
    change r*(p-1)*(q-1)  <  E*t at hSlope
    exact (not_lt_of_ge (I.trans H.le)) hSlope
  by_contra! h
  have eq:t=q:=by omega
  rw[eq] at ht
  exact (hq.coprime_iff_not_dvd.mp hcq) (Nat.dvd_of_mem_primeFactors ht)

end Pair78

namespace Pair78

theorem cofactor_residue158 {r m B:ℕ} (hr:1 < r) (hr2:r^2%6=1)
    (hD:r^2 ∣ 6*(r+1)^2*m+B^2):
    m ≡ ((5*r^2+1) / 6)*((2*r-1)*B^2) [MOD r^2] := by
  let I:ℕ:=(5*r^2+1) / 6
  have hZ:(r:ℤ)^2 ∣ 6*((r:ℤ)+1)^2*(m:ℤ)+(B:ℤ)^2:=by exact_mod_cast hD
  have hMul:(r:ℤ)^2 ∣ (1-2*(r:ℤ))*(6*((r:ℤ)+1)^2*(m:ℤ)+(B:ℤ)^2):=
    dvd_mul_of_dvd_right hZ _
  have E:(1-2*(r:ℤ))*(6*((r:ℤ)+1)^2*(m:ℤ)+(B:ℤ)^2)=
      (6*(m:ℤ)+(1-2*(r:ℤ))*(B:ℤ)^2)+(r:ℤ)^2*(-6*(2*(r:ℤ)+3)*(m:ℤ)):=by ring
  rw[E] at hMul
  have hZ2:(r:ℤ)^2 ∣ 6*(m:ℤ)+(1-2*(r:ℤ))*(B:ℤ)^2:=by
    have H:=dvd_sub hMul (dvd_mul_right ((r:ℤ)^2) (-6*(2*(r:ℤ)+3)*(m:ℤ)))
    simpa only[add_sub_cancel_right] using H
  have hM:((2*r-1)*B^2) ≡ 6*m [MOD r^2]:=by
    apply Nat.modEq_iff_dvd.mpr
    push_cast [Nat.cast_sub (show 1 ≤ 2*r by omega)]
    have E:(6*(m:ℤ)-((2*(r:ℤ)-1)*(B:ℤ)^2))=6*(m:ℤ)+(1-2*(r:ℤ))*(B:ℤ)^2:=by ring
    rwa[E]
  have hInvD:6 ∣ 5*r^2+1:=by
    apply Nat.dvd_of_mod_eq_zero
    rw[Nat.add_mod,Nat.mul_mod,hr2]
  have hInv:6*I=5*r^2+1:=Nat.mul_div_cancel' hInvD
  have hM':I*((2*r-1)*B^2) ≡ I*(6*m) [MOD r^2]:=hM.mul_left I
  have hIE:I*(6*m)=(5*r^2+1)*m:=by
    nlinarith only[congrArg (fun x:ℕ=>x*m) hInv]
  rw[hIE] at hM'
  have hEnd:(5*r^2+1)*m ≡ m [MOD r^2]:=by
    apply Nat.modEq_iff_dvd.mpr
    push_cast
    refine ⟨-5*(m:ℤ),?_⟩
    ring
  exact (hM'.trans hEnd).symm

theorem cofactor_square_residue158 {r p q m B s:ℕ} (hr:r.Prime) (hr11:11 ≤ r)
    (hBM:B*(p*q)=carrier152 r) (hU:(p*q)^2*m+6=r^2*s):
    r^2 ∣ 6*(r+1)^2*m+B^2 := by
  have hD:r^2 ∣ (carrier152 r)^2*m+6*B^2:=by
    refine ⟨s*B^2,?_⟩
    rw[←hBM]
    nlinarith only[congrArg (fun x:ℕ=>B^2*x) hU]
  have hI:(carrier152 r)^2*m+6*B^2=
      6*(6*(r+1)^2*m+B^2)+r^2*((r-1)*(carrier152 r+6*(r+1))*m):=by
    dsimp[carrier152]
    ring
  rw[hI] at hD
  have hD2:r^2 ∣ 6*(6*(r+1)^2*m+B^2):=by
    have E:=Nat.dvd_sub hD (dvd_mul_right (r^2) ((r-1)*(carrier152 r+6*(r+1))*m))
    simpa only[Nat.add_sub_cancel] using E
  have hC:r.Coprime 6:=hr.coprime_iff_not_dvd.mpr (fun H=>by have:=Nat.le_of_dvd (by decide:0 < 6) H;omega)
  exact (hC.pow_left 2).dvd_of_dvd_mul_left hD2

/-- Both normalized cofactor moments and the cofactor itself occupy
explicit congruence classes throughout the broad sector. -/
theorem cofactor_congruence158 {u r s p q m B:ℕ} (hr:r.Prime) (hs:s.Prime) (hrs:r ≠ s)
    (hR:4096 ≤ r) (hOddR:Odd r) (hp:p.Prime) (hq:q.Prime) (hrp:r < p) (hpq:p < q)
    (hcp:p.Coprime m) (hcq:q.Coprime m) (hU:u=p^2*q^2*m) (hab:u+6=r^2*s)
    (hphi:(u+6).totient=u.totient+12) (hBM:B*(p*q)=carrier152 r)
    (hP:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hS:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r)
    (hCP:(p*q).Coprime (beta154 r p q*m.totient))
    (hCS:((p*q)^2).Coprime (gamma154 r p q*σ 1 m)):
    (m ≡ ((5*r^2+1) / 6)*((2*r-1)*B^2) [MOD r^2]) ∧
    (∀ x:ℕ,alpha154 p q*x+12≡0 [MOD r]→ beta154 r p q*x+B≡0 [MOD p*q]→
      x≡m.totient [MOD r*(p*q)]) ∧
    (∀ x:ℕ,gamma154 r p q*x≡sigmaCarrier154 r [MOD (p*q)^2]→x≡σ 1 m [MOD (p*q)^2]) := by
  have hUW:u=(p*q)^2*m:=by rw[hU];ring
  have hU':(p*q)^2*m+6=r^2*s:=by simpa only[hUW] using hab
  have h3:¬3 ∣ r:=by
    intro H
    rcases (Nat.dvd_prime hr).mp H with H|H <;> omega
  have h3m:r%3 ≠ 0:=fun H=>h3 (Nat.dvd_of_mod_eq_zero H)
  have hOdd:=Nat.odd_iff.mp hOddR
  have h6:r%6=1 ∨ r%6=5:=by omega
  have h6s:r^2%6=1:=by
    rw[Nat.pow_mod]
    rcases h6 with H|H <;> rw[H]
  have hD:=cofactor_square_residue158 hr (by omega) hBM hU'
  have hM:=cofactor_residue158 (by omega:1 < r) h6s hD
  obtain ⟨_,_,hUnique,hSU⟩:=moment_residues154 hP hS hCP hCS
  obtain ⟨_,_,_,hCRT⟩:=cofactor_phi_crt154 hR hr hs hrs hp hq hpq.ne hrp (by omega)
    hcp hcq hU hab hphi hUnique
  exact ⟨hM,hCRT,hSU⟩

/-- For any large prime r the phi carrier and sigma carrier have only
the exceptional shared prime 29; no modulo-12 auxiliary assumption
is needed. -/
theorem common_carrier158 {r B l:ℕ} (hr:r.Prime) (hR:4096 ≤ r) (hOddR:Odd r)
    (hBA:B ∣ carrier152 r) (hB:l ∣ B) (hC:l ∣ sigmaCarrier154 r):l ∣ 29 := by
  have hA:l ∣ carrier152 r:=dvd_trans hB hBA
  have hD:l ∣ 348:=carrier_bezout154 hr.one_le hA hC
  have hO:Odd (sigmaCarrier154 r):=Nat.odd_iff.mpr (sigmaCarrier_odd154 (Nat.odd_iff.mp hOddR))
  have hlO:Odd l:=hO.of_dvd_nat hC
  have h3:¬3 ∣ r:=by
    intro H
    rcases (Nat.dvd_prime hr).mp H with H|H <;> omega
  have h3m:r%3 ≠ 0:=fun H=>h3 (Nat.dvd_of_mod_eq_zero H)
  have hl3:¬3 ∣ l:=by
    intro H
    have H1:carrier152 r%3=0:=Nat.mod_eq_zero_of_dvd (dvd_trans H hA)
    have H2:sigmaCarrier154 r%3=0:=Nat.mod_eq_zero_of_dvd (dvd_trans H hC)
    have hrmod:r%3=1 ∨ r%3=2:=by omega
    rcases hrmod with E|E
    · unfold sigmaCarrier154 at H2
      norm_num [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,E] at H2
    · have hSub:(r-1)%3=1:=by omega
      unfold carrier152 at H1
      norm_num [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,E,hSub] at H1
  have c2:l.Coprime 2:=hlO.coprime_two_right
  have c3:l.Coprime 3:=((by decide:Nat.Prime 3).coprime_iff_not_dvd.mpr hl3).symm
  have C:l.Coprime 12:=by
    have E: l.Coprime (2^2*3):=(c2.pow_right 2).mul_right c3
    simpa using E
  have H:l ∣ 12*29:=by simpa using hD
  exact C.dvd_of_dvd_mul_left H

end Pair78


namespace Pair78

/-- The sum of the two squarefree normalized moments is at least
2m, and strictly larger as soon as two simple primes occur. -/
private theorem sym_prod160 (S:Finset ℕ) (h:∀ t ∈ S,2 ≤ t):
    let M:ℤ:=∏ t ∈ S,(t:ℤ)
    let P:ℤ:=∏ t ∈ S,((t:ℤ)-1)
    let Q:ℤ:=∏ t ∈ S,((t:ℤ)+1)
    1 ≤ P ∧ P ≤ M ∧ M ≤ Q ∧ 2*M ≤ P+Q ∧
      (0  <  S.card → 2 ≤ Q-P) ∧ (2 ≤ S.card → 2*M+2 ≤ P+Q) := by
  classical
  induction S using Finset.induction_on with
  |empty=>simp
  |@insert t S ht ih=>
    have ht2:2 ≤ (t:ℤ):=by exact_mod_cast h t (Finset.mem_insert_self _ _)
    let M:ℤ:=∏ t ∈ S,(t:ℤ)
    let P:ℤ:=∏ t ∈ S,((t:ℤ)-1)
    let Q:ℤ:=∏ t ∈ S,((t:ℤ)+1)
    obtain ⟨hP,hPM,hMQ,hSym,hGap,hStrict⟩:=ih (fun q hq=>h q (Finset.mem_insert_of_mem hq))
    change 1 ≤ P at hP
    change P ≤ M at hPM
    change M ≤ Q at hMQ
    change 2*M ≤ P+Q at hSym
    change 0  <  S.card → 2 ≤ Q-P at hGap
    simp only[Finset.prod_insert ht,Finset.card_insert_of_notMem ht]
    change 1 ≤ ((t:ℤ)-1)*P ∧ ((t:ℤ)-1)*P ≤ t*M ∧ t*M ≤ ((t:ℤ)+1)*Q ∧
      2*((t:ℤ)*M) ≤ ((t:ℤ)-1)*P+((t:ℤ)+1)*Q ∧
      (0  <  S.card+1 → 2 ≤ ((t:ℤ)+1)*Q-((t:ℤ)-1)*P) ∧
      (2 ≤ S.card+1 → 2*((t:ℤ)*M)+2 ≤ ((t:ℤ)-1)*P+((t:ℤ)+1)*Q)
    have hT:0 ≤ (t:ℤ):=by omega
    have hM:1 ≤ M:=by omega
    have hQ:1 ≤ Q:=by omega
    have I:=mul_le_mul_of_nonneg_left hPM hT
    have J:=mul_le_mul_of_nonneg_left hMQ hT
    have K:=mul_le_mul_of_nonneg_left hSym hT
    have L:=mul_nonneg hT (show 0 ≤ Q-P by omega)
    have P1:=mul_nonneg (show 0 ≤ (t:ℤ)-2 by omega) (show 0 ≤ P by omega)
    refine ⟨by nlinarith only[P1,hP],by nlinarith only[I,hP],by nlinarith only[J,hQ],by nlinarith only[K,hPM,hMQ],?_,?_⟩
    · intro _
      nlinarith only[L,hP,hQ]
    · intro h2
      have E:=hGap (by omega)
      nlinarith only[K,E]

private theorem cofactor_sym160 {m:ℕ} (hm:m ≠ 0)
    (he:∀ t ∈ m.primeFactors,m.factorization t=1):
    (2:ℤ)*m ≤ (m.totient:ℤ)+(σ 1 m:ℤ) ∧
    (2 ≤ m.primeFactors.card → (2:ℤ)*m+2 ≤ (m.totient:ℤ)+(σ 1 m:ℤ)) := by
  obtain ⟨hP0,hQ0⟩:=squarefree_moments154 hm he
  have hM:(m:ℤ)=∏ t ∈ m.primeFactors,(t:ℤ):=by
    rw[←Nat.cast_prod,product156 hm he]
  have hP:(m.totient:ℤ)=∏ t ∈ m.primeFactors,((t:ℤ)-1):=by
    rw[hP0,Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro t ht
    exact Nat.cast_sub (Nat.prime_of_mem_primeFactors ht).one_le
  have hQ:(σ 1 m:ℤ)=∏ t ∈ m.primeFactors,((t:ℤ)+1):=by
    rw[hQ0,Nat.cast_prod]
    push_cast <;> rfl
  have I:=sym_prod160 m.primeFactors (fun t ht=>(Nat.prime_of_mem_primeFactors ht).two_le)
  dsimp only at I
  rw[←hM,←hP,←hQ] at I
  exact ⟨I.2.2.2.1,I.2.2.2.2.2⟩

private def symL160 (r W E:ℤ):ℤ:=
    -2*E^3+E^2*(W*r+5*W+6*r)+E*(-3*W^2+3*W*r^2-9*W*r-6*r^2)
      -3*W^2*r^2+3*W^2*r-3*W*r^3+3*W*r^2

/-- The second symmetric moment forces a strict positive polynomial
in the reciprocal-slope E. No asymptotic approximation or extra
cofactor-size assumption is needed. -/
theorem symmetric_slope160 {r p q m B:ℕ} (hR:4096 ≤ r) (hrp:r  <  p) (hpq:p  <  q)
    (hm:m ≠ 0) (he:∀ t ∈ m.primeFactors,m.factorization t=1)
    (hk:2 ≤ m.primeFactors.card) (hB:0  <  B) (hE:r*(p+q-1)  <  p*q)
    (hP:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hS:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r):
    let W:ℤ:=(p:ℤ)*q
    let E:ℤ:=W-(r:ℤ)*((p:ℤ)+q-1)
    0  <  symL160 r W E ∧
      symL160 r W E*m+(beta154 r p q:ℤ)*sigmaCarrier154 r-(gamma154 r p q:ℤ)*B=
        (beta154 r p q:ℤ)*gamma154 r p q*((m.totient:ℤ)+(σ 1 m:ℤ)-2*m) := by
  let R:ℤ:=r
  let W:ℤ:=(p:ℤ)*q
  let T:ℤ:=(p:ℤ)+q-1
  let E:ℤ:=W-R*T
  let β:ℤ:=beta154 r p q
  let γ:ℤ:=gamma154 r p q
  let A:ℤ:=(R-1)*W
  let D:ℤ:=(R^2+R+1)*W^2
  let C:ℤ:=sigmaCarrier154 r
  have hRZ:4096 ≤ R:=by dsimp[R];exact_mod_cast hR
  have hpZ:R  <  (p:ℤ):=by dsimp[R];exact_mod_cast hrp
  have hqZ:(p:ℤ)  <  q:=by exact_mod_cast hpq
  have hβ:β=R*((p:ℤ)-1)*((q:ℤ)-1):=by dsimp[β,beta154,R];push_cast [Nat.cast_sub (by omega:1 ≤ p),Nat.cast_sub (by omega:1 ≤ q)];ring
  have hγ:γ=R^2*((p:ℤ)^2+p+1)*((q:ℤ)^2+q+1):=by dsimp[γ,gamma154,R];push_cast <;> ring
  have hCZ:C=R^4+R^3+3*R^2+6*R+6:=by dsimp[C,sigmaCarrier154,R] <;> push_cast <;> ring
  have hβ0:0  <  β:=by rw[hβ];exact mul_pos (mul_pos (by omega) (by omega)) (by omega)
  have hW0:0  <  W:=by dsimp[W];exact mul_pos (by omega) (by omega)
  have hE0:0  <  E:=by dsimp[E,W,R,T];zify[show 1 ≤ p+q by omega] at hE;omega
  have hBetaId:β=A+E:=by rw[hβ];dsimp[A,E,W,T];ring
  have hG:γ=R^2*(W^2+W*T+T^2+3*T+3):=by rw[hγ];dsimp[W,T];ring
  have hDId:D-γ=(R+2)*W*E-E^2+3*R*E-3*R*W-3*R^2:=by
    rw[hG];dsimp[D,E];ring
  have hL:β*(D-γ)-γ*E=symL160 R W E:=by
    rw[hDId,hBetaId]
    have hγ':γ=D-((R+2)*W*E-E^2+3*R*E-3*R*W-3*R^2):=by omega
    rw[hγ'];dsimp[A,D,symL160];ring
  have hPhi:A*m=β*m.totient+B:=by
    dsimp[A,W,R,β]
    zify[show 1 ≤ r by omega] at hP
    exact hP
  have hSig:γ*(σ 1 m:ℤ)=D*m+C:=by dsimp[D,W,R,γ,C];exact_mod_cast hS
  have hSym:2*m+2 ≤ (m.totient:ℤ)+(σ 1 m:ℤ):=(cofactor_sym160 hm he).2 hk
  have hMoment:symL160 R W E*m+β*C-γ*B=β*γ*((m.totient:ℤ)+(σ 1 m:ℤ)-2*m):=by
    have J:=congrArg (fun z:ℤ=>γ*z) hPhi
    have K:=congrArg (fun z:ℤ=>β*z) hSig
    have L:=congrArg (fun z:ℤ=>γ*m*z) hBetaId
    rw[←hL]
    nlinarith only[J,K,L]
  have hGbig:C  <  γ:=by
    have hP2:R^2 ≤ (p:ℤ)^2+p+1:=by nlinarith only[mul_nonneg (show 0 ≤ (p:ℤ)-R by omega) (show 0 ≤ (p:ℤ)+R by omega),hpZ,hRZ]
    have hQ2:R^2 ≤ (q:ℤ)^2+q+1:=by nlinarith only[mul_nonneg (show 0 ≤ (q:ℤ)-R by omega) (show 0 ≤ (q:ℤ)+R by omega),hqZ,hpZ,hRZ]
    have I:=mul_le_mul hP2 hQ2 (sq_nonneg R) (by nlinarith only[hpZ,hRZ]:0 ≤ (p:ℤ)^2+p+1)
    have J:=mul_le_mul_of_nonneg_left I (sq_nonneg R)
    have hBound:C < R^6:=by
      rw[hCZ]
      have U1:=mul_nonneg (show 0 ≤ R-2 by omega) (sq_nonneg R)
      have U2:=mul_nonneg (show 0 ≤ R-2 by omega) (show 0 ≤ R^3 by positivity)
      have U3:=mul_nonneg (show 0 ≤ R^2-4 by nlinarith only[hRZ]) (show 0 ≤ R^4 by positivity)
      nlinarith only[hRZ,U1,U2,U3,mul_nonneg (show 0 ≤ R-2 by omega) (show 0 ≤ R by omega)]
    rw[hγ]
    nlinarith only[J,hBound]
  have hγ0:0 < γ:=by rw[hγ];positivity
  have hS2:=mul_le_mul_of_nonneg_left hSym (show 0 ≤ β*γ by positivity)
  have hDiff:=mul_pos hβ0 (sub_pos.mpr hGbig)
  have hBTerm:0 ≤ γ*(B:ℤ):=mul_nonneg hγ0.le (Int.natCast_nonneg _)
  have hLM:0 < symL160 R W E*m:=by nlinarith only[hMoment,hS2,hDiff,hBTerm,mul_nonneg hβ0.le hγ0.le]
  exact ⟨pos_of_mul_pos_left hLM (Int.natCast_nonneg _),hMoment⟩

end Pair78

namespace Pair78

private theorem repeated_defect_exact160 {u p q m:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hpq:p ≠ q) (hcp:p.Coprime m) (hcq:q.Coprime m) (hU:u=p^2*q^2*m):
    let W:ℤ:=(p:ℤ)*q
    let R:ℤ:=((p:ℤ)^3-1)*((q:ℤ)^3-1)
    let S:ℤ:=(p:ℤ)^3+(q:ℤ)^3-1
    (u:ℤ)^2-(u.totient:ℤ)*(σ 1 u:ℤ)=W*S*m^2+W*R*((m:ℤ)^2-(m.totient:ℤ)*(σ 1 m:ℤ)) := by
  have hPQ:Nat.Coprime (p^2) (q^2):=(((Nat.coprime_primes hp hq).mpr hpq).pow_left 2).pow_right 2
  have hCM:Nat.Coprime (p^2*q^2) m:=Nat.Coprime.mul_left (hcp.pow_left _) (hcq.pow_left _)
  have hPh:u.totient=p*(p-1)*q*(q-1)*m.totient:=by
    rw[hU,Nat.totient_mul hCM,Nat.totient_mul hPQ,
      Nat.totient_prime_pow hp (by decide:0  <  2),Nat.totient_prime_pow hq (by decide:0  <  2)]
    ring
  have hS0 (t:ℕ)(ht:t.Prime):σ 1 (t^2)=t^2+t+1:=by
    rw[sigma_one_apply_prime_pow ht]
    norm_num[Finset.sum_range_succ,pow_succ]
    ring
  have hSig:σ 1 u=(p^2+p+1)*(q^2+q+1)*σ 1 m:=by
    rw[hU,isMultiplicative_sigma.map_mul_of_coprime hCM,isMultiplicative_sigma.map_mul_of_coprime hPQ,hS0 p hp,hS0 q hq]
  have hUZ:(u:ℤ)=(p:ℤ)^2*(q:ℤ)^2*m:=by exact_mod_cast hU
  have hPhZ:(u.totient:ℤ)=(p:ℤ)*((p:ℤ)-1)*(q:ℤ)*((q:ℤ)-1)*m.totient:=by
    zify[hp.one_le,hq.one_le] at hPh
    exact hPh
  have hSigZ:(σ 1 u:ℤ)=((p:ℤ)^2+p+1)*((q:ℤ)^2+q+1)*(σ 1 m:ℤ):=by exact_mod_cast hSig
  dsimp only
  rw[hUZ,hPhZ,hSigZ]
  ring

/-- The opposite direction to the retained Cauchy bound. The exact
upper partner gives a strict defect lower bound; squarefree symmetry
bounds its cofactor contribution by the square of the totient defect. -/
theorem lower_slope160 {u r s p q m B:ℕ} (hr:r.Prime) (hs:s.Prime) (hrs:r ≠ s)
    (hR:4096 ≤ r) (hp:p.Prime) (hq:q.Prime) (hpq:p ≠ q)
    (hcp:p.Coprime m) (hcq:q.Coprime m) (hm:m ≠ 0)
    (he:∀ t ∈ m.primeFactors,m.factorization t=1)
    (hU:u=p^2*q^2*m) (hab:u+6=r^2*s)
    (hphi:(u+6).totient=u.totient+12) (hsig:σ 1 (u+6)=σ 1 u+4)
    (hB:B  <  m) (hGap:r*(p+q-1)  <  p*q)
    (hP:(r-1)*(p*q)*m=beta154 r p q*m.totient+B):
    let W:ℤ:=(p:ℤ)*q
    let E:ℤ:=W-(r:ℤ)*((p:ℤ)+q-1)
    let R:ℤ:=((p:ℤ)^3-1)*((q:ℤ)^3-1)
    let S:ℤ:=(p:ℤ)^3+(q:ℤ)^3-1
    (beta154 r p q:ℤ)^2*(W^3-(r:ℤ)^3*S)  <  (r:ℤ)^3*R*(E+1)^2 := by
  let W:ℤ:=(p:ℤ)*q
  let E:ℤ:=W-(r:ℤ)*((p:ℤ)+q-1)
  let R:ℤ:=((p:ℤ)^3-1)*((q:ℤ)^3-1)
  let S:ℤ:=(p:ℤ)^3+(q:ℤ)^3-1
  let A:ℤ:=(m:ℤ)-m.totient
  let D:ℤ:=(u:ℤ)^2-(u.totient:ℤ)*(σ 1 u:ℤ)
  let β:ℤ:=beta154 r p q
  have hpZ:2 ≤ (p:ℤ):=by exact_mod_cast hp.two_le
  have hqZ:2 ≤ (q:ℤ):=by exact_mod_cast hq.two_le
  have hrZ:4096 ≤ (r:ℤ):=by exact_mod_cast hR
  have hM:0  <  (m:ℤ):=by exact_mod_cast Nat.pos_of_ne_zero hm
  have hW:0  <  W:=mul_pos (by omega) (by omega)
  have hR0:0  <  R:=by
    dsimp[R]
    have I:1  <  (p:ℤ)^3:=by have J:=pow_le_pow_left₀ (by norm_num:0 ≤ (2:ℤ)) hpZ 3;norm_num at J;omega
    have J:1  <  (q:ℤ)^3:=by have J:=pow_le_pow_left₀ (by norm_num:0 ≤ (2:ℤ)) hqZ 3;norm_num at J;omega
    exact mul_pos (by omega) (by omega)
  have hβ:β=(r:ℤ)*((p:ℤ)-1)*((q:ℤ)-1):=by
    dsimp[β,beta154]
    push_cast[Nat.cast_sub hp.one_le,Nat.cast_sub hq.one_le];ring
  have hβ0:0  <  β:=by rw[hβ];exact mul_pos (mul_pos (by omega) (by omega)) (by omega)
  have hET:0  <  E:=by dsimp[E,W];zify[show 1 ≤ p+q by omega] at hGap;omega
  have hBetaId:β=((r:ℤ)-1)*W+E:=by rw[hβ];dsimp[W,E];ring
  have hA0:0 ≤ A:=by dsimp[A];exact sub_nonneg.mpr (by exact_mod_cast Nat.totient_le m)
  have hMom:((r:ℤ)-1)*W*m=β*m.totient+B:=by
    dsimp[W,β]
    zify[hr.one_le] at hP
    exact hP
  have hA:β*A=E*m+B:=by
    have I:=congrArg (fun z:ℤ=>z*m) hBetaId
    dsimp[A];nlinarith only[I,hMom]
  have hBl:(B:ℤ) < m:=by exact_mod_cast hB
  have hAl:β*A  <  (E+1)*m:=by rw[hA];nlinarith only[hBl]
  have hSq:(β*A)^2  <  ((E+1)*m)^2:=by
    apply sq_lt_sq'
    · have I:=mul_nonneg hβ0.le hA0
      have J:=mul_pos (show 0 < E+1 by omega) hM
      omega
    · exact hAl
  have hSym:2*m ≤ (m.totient:ℤ)+(σ 1 m:ℤ):=(cofactor_sym160 hm he).1
  have hSimple:(m:ℤ)^2-(m.totient:ℤ)*(σ 1 m:ℤ) ≤ A^2:=by
    have J:=mul_nonneg (Int.natCast_nonneg m.totient) (sub_nonneg.mpr hSym)
    dsimp[A];nlinarith only[J]
  have hDef:=repeated_defect_exact160 hp hq hpq hcp hcq hU
  change D=W*S*m^2+W*R*((m:ℤ)^2-(m.totient:ℤ)*(σ 1 m:ℤ)) at hDef
  have hHi:D ≤ W*S*m^2+W*R*A^2:=by
    have I:=mul_le_mul_of_nonneg_left hSimple (mul_nonneg hW.le hR0.le)
    nlinarith only[I,hDef]
  have hExact:=defect_exact156 hr hs hrs hab hphi hsig
  have hDefN:((r:ℤ)^3)*D+36=(u:ℤ)^2+(defectExtra156 r s:ℤ):=by
    have I:=hExact.2
    zify[hExact.1] at I
    exact I
  have hN:36  <  (defectExtra156 r s:ℤ):=by
    dsimp[defectExtra156]
    push_cast
    have I:36 < (r:ℤ)^7:=by
      have h11:11 ≤ (r:ℤ):=by omega
      have J:=pow_le_pow_left₀ (by norm_num:0 ≤ (11:ℤ)) h11 7
      norm_num at J
      omega
    have J:0 ≤ 4*(r:ℤ)^5*s+8*(r:ℤ)^5+8*(r:ℤ)^4*s+15*(r:ℤ)^4+12*(r:ℤ)^3*s+12*(r:ℤ)^2*s:=by positivity
    nlinarith only[I,J]
  have hU':(u:ℤ)=W^2*m:=by rw[show (u:ℤ)=(p:ℤ)^2*(q:ℤ)^2*m by exact_mod_cast hU];dsimp[W];ring
  have hLo:W^4*m^2 < (r:ℤ)^3*D:=by rw[hU'] at hDefN;nlinarith only[hDefN,hN]
  have hScale:=mul_le_mul_of_nonneg_left hHi (show 0 ≤ (r:ℤ)^3 by positivity)
  have hF:W*((m:ℤ)^2*(W^3-(r:ℤ)^3*S))  <  W*((r:ℤ)^3*R*A^2):=by
    nlinarith only[hLo,hScale]
  have hF':(m:ℤ)^2*(W^3-(r:ℤ)^3*S) < (r:ℤ)^3*R*A^2:=lt_of_mul_lt_mul_left hF hW.le
  have hG:=mul_lt_mul_of_pos_left hF' (sq_pos_of_pos hβ0)
  have hJ:=mul_lt_mul_of_pos_left hSq (mul_pos (by positivity:0 < (r:ℤ)^3) hR0)
  have hFinal:(m:ℤ)^2*(β^2*(W^3-(r:ℤ)^3*S)) < (m:ℤ)^2*((r:ℤ)^3*R*(E+1)^2):=by
    nlinarith only[hG,hJ]
  exact lt_of_mul_lt_mul_left hFinal (sq_nonneg _)

/-- A clean necessary slope lower bound, retaining the positive gap
from the two repeated primes. This is complementary to R158's upper
bound and holds even when the lower repeated base is close to r. -/
theorem slope_size160 {r p q:ℕ} (hR:4096 ≤ r) (hrp:r  <  p) (hpq:p  <  q)
    (hGap:r*(p+q-1)  <  p*q)
    (hLower:(beta154 r p q:ℤ)^2*(((p:ℤ)*q)^3-(r:ℤ)^3*((p:ℤ)^3+(q:ℤ)^3-1))  < 
      (r:ℤ)^3*((p:ℤ)^3-1)*((q:ℤ)^3-1)*(((p:ℤ)*q-(r:ℤ)*((p:ℤ)+q-1))+1)^2):
    let E:ℤ:=(p:ℤ)*q-(r:ℤ)*((p:ℤ)+q-1)
    2*(r:ℤ)^2*((p:ℤ)+q) < (E+1)^2 := by
  let R:ℤ:=r
  let P:ℤ:=p
  let Q:ℤ:=q
  let W:=P*Q
  let T:=P+Q-1
  let E:=W-R*T
  let U:ℤ:=(P-1)*(Q-1)
  let G:ℤ:=(P^2+P+1)*(Q^2+Q+1)
  let β:ℤ:=beta154 r p q
  have hRZ:4096 ≤ R:=by dsimp[R];exact_mod_cast hR
  have hP:R < P:=by dsimp[R,P];exact_mod_cast hrp
  have hQ:P < Q:=by dsimp[P,Q];exact_mod_cast hpq
  have hU:0 < U:=mul_pos (by omega) (by omega)
  have hG:0 < G:=by dsimp[G];positivity
  have hβ:β=R*U:=by dsimp[β,beta154,R,U,P,Q];push_cast[Nat.cast_sub (by omega:1 ≤ p),Nat.cast_sub (by omega:1 ≤ q)];ring
  have hW:0 < W:=mul_pos (by omega) (by omega)
  have hT:0 ≤ T:=by omega
  have hE:0 < E:=by dsimp[E,W,R,T,P,Q];zify[show 1 ≤ p+q by omega] at hGap;omega
  have hPoly:W^3-R^3*(P^3+Q^3-1)≥3*R^3*(P+Q)*U:=by
    have F:W^3-R^3*(P^3+Q^3-1)=E*(W^2+W*(R*T)+(R*T)^2)+3*R^3*(P+Q)*U:=by
      dsimp[E,W,T,U];ring
    have J:0 ≤ E*(W^2+W*(R*T)+(R*T)^2):=mul_nonneg hE.le (by positivity)
    omega
  change β^2*(W^3-R^3*(P^3+Q^3-1)) < R^3*(P^3-1)*(Q^3-1)*(E+1)^2 at hLower
  have hScaled:=mul_le_mul_of_nonneg_left hPoly (sq_nonneg β)
  have hBound:β^2*(3*R^3*(P+Q)*U) < R^3*U*G*(E+1)^2:=by
    have F:(P^3-1)*(Q^3-1)=U*G:=by dsimp[U,G];ring
    nlinarith only[hScaled,hLower,congrArg (fun z:ℤ=>R^3*z*(E+1)^2) F]
  rw[hβ] at hBound
  have J:(R^3*U)*(3*R^2*(P+Q)*U^2) < (R^3*U)*(G*(E+1)^2):=by
    nlinarith only[hBound]
  have J':3*R^2*(P+Q)*U^2 < G*(E+1)^2:=lt_of_mul_lt_mul_left J (by positivity)
  have hPbound:5*(P^2+P+1) ≤ 6*(P-1)^2:=by
    have I:=mul_nonneg (show 0 ≤ P-17 by omega) (show 0 ≤ P by omega)
    nlinarith only[I]
  have hQbound:5*(Q^2+Q+1) ≤ 6*(Q-1)^2:=by
    have I:=mul_nonneg (show 0 ≤ Q-17 by omega) (show 0 ≤ Q by omega)
    nlinarith only[I]
  have hGbound:2*G ≤ 3*U^2:=by
    have I:=mul_le_mul hPbound hQbound (by positivity:0 ≤ 5*(Q^2+Q+1)) (by positivity:0 ≤ 6*(P-1)^2)
    have J:0 ≤ U^2:=sq_nonneg _
    dsimp[G,U] at *
    nlinarith only[I,J]
  have I:=mul_le_mul_of_nonneg_right hGbound (sq_nonneg (E+1))
  have L:(3*U^2)*(2*R^2*(P+Q)) < (3*U^2)*(E+1)^2:=by nlinarith only[J',I]
  exact lt_of_mul_lt_mul_left L (by positivity)

end Pair78

namespace Pair78

private def oneClass160 (m:ℕ):ℕ:=(m.primeFactors.filter fun t=>t%4=1).card
private def threeClass160 (m:ℕ):ℕ:=(m.primeFactors.filter fun t=>t%4=3).card

private theorem weighted_two160 (S:Finset ℕ) (f:ℕ→ℕ) (Q:ℕ→Prop) [DecidablePred Q]
    (h2:∀ t ∈ S,2∣f t) (h4:∀ t ∈ S,Q t→4∣f t):
    2^(S.card+(S.filter Q).card) ∣ ∏ t ∈ S,f t := by
  classical
  induction S using Finset.induction_on with
  |empty=>simp
  |@insert t S ht ih=>
    have I:=ih (fun u hu=>h2 u (Finset.mem_insert_of_mem hu))
      (fun u hu=>h4 u (Finset.mem_insert_of_mem hu))
    rw[Finset.prod_insert ht,Finset.card_insert_of_notMem ht,Finset.filter_insert]
    by_cases hQ:Q t
    · rw[if_pos hQ,Finset.card_insert_of_notMem (fun H=>ht (Finset.mem_filter.mp H).1)]
      rw[show S.card+1+((S.filter Q).card+1)=2+(S.card+(S.filter Q).card) by omega,pow_add]
      exact Nat.mul_dvd_mul (by simpa using h4 t (Finset.mem_insert_self _ _) hQ) I
    · rw[if_neg hQ,show S.card+1+(S.filter Q).card=1+(S.card+(S.filter Q).card) by omega,pow_add,pow_one]
      exact Nat.mul_dvd_mul (h2 t (Finset.mem_insert_self _ _)) I

/-- The extra factors of two contributed by the two odd residue
classes are retained individually, instead of using only 2^k. -/
theorem dyadic_moments160 {m:ℕ} (hm:m ≠ 0) (hOdd:Odd m)
    (he:∀ t ∈ m.primeFactors,m.factorization t=1):
    2^(m.primeFactors.card+oneClass160 m)∣m.totient ∧
    2^(m.primeFactors.card+threeClass160 m)∣σ 1 m ∧
    oneClass160 m+threeClass160 m=m.primeFactors.card := by
  obtain ⟨hP,hS⟩:=squarefree_moments154 hm he
  have hO(t:ℕ)(ht:t ∈ m.primeFactors):Odd t:=hOdd.of_dvd_nat (Nat.dvd_of_mem_primeFactors ht)
  have hMod(t:ℕ)(ht:t ∈ m.primeFactors):t%4=1 ∨ t%4=3:=by
    have E:=Nat.odd_iff.mp (hO t ht)
    omega
  refine ⟨?_,?_,?_⟩
  · rw[hP]
    exact weighted_two160 m.primeFactors (fun t=>t-1) (fun t=>t%4=1)
      (fun t ht=>by have E:=Nat.odd_iff.mp (hO t ht);omega)
      (fun t ht hc=>by omega)
  · rw[hS]
    exact weighted_two160 m.primeFactors (fun t=>t+1) (fun t=>t%4=3)
      (fun t ht=>by have E:=Nat.odd_iff.mp (hO t ht);omega)
      (fun t ht hc=>by omega)
  · dsimp[oneClass160,threeClass160]
    have E:(m.primeFactors.filter (fun t=>t%4=3))=m.primeFactors.filter (fun t=>¬t%4=1):=by
      ext t
      simp only[Finset.mem_filter]
      constructor
      · intro H;exact ⟨H.1,by omega⟩
      · intro H;exact ⟨H.1,by rcases hMod t H.1 with h|h <;> omega⟩
    rw[E]
    exact Finset.card_filter_add_card_filter_not _

/-- Sharp two-class divisibility of the dyadic carrier. Each repeated
prime contributes at least one further factor 2 to beta, while the
upper repeated base contributes one to r-1. -/
theorem weighted_carrier160 {r p q m B:ℕ} (hr:Odd r) (hp:Odd p) (hq:Odd q)
    (hR:1 ≤ r) (hm:m ≠ 0) (hOdd:Odd m) (he:∀ t ∈ m.primeFactors,m.factorization t=1)
    (hBM:B*(p*q)=carrier152 r)
    (hP:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hS:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r):
    2^(m.primeFactors.card+min (threeClass160 m) (oneClass160 m+1))∣dyadicCarrier158 r := by
  let k:=m.primeFactors.card
  let a:=oneClass160 m
  let c:=threeClass160 m
  let l:=k+min c (a+1)
  let W:=p*q
  let D:=r^2+r+1
  let C:=dyadicCarrier158 r
  obtain ⟨hPhi,hSigD,hCounts⟩:=dyadic_moments160 hm hOdd he
  have hR2:2∣r-1:=by have J:=Nat.odd_iff.mp hr;omega
  have hp2:2∣p-1:=by have J:=Nat.odd_iff.mp hp;omega
  have hq2:2∣q-1:=by have J:=Nat.odd_iff.mp hq;omega
  have hB4:4∣beta154 r p q:=by
    have I:2*2∣(p-1)*(q-1):=Nat.mul_dvd_mul hp2 hq2
    unfold beta154
    rw[mul_assoc]
    exact dvd_mul_of_dvd_right (by simpa using I) _
  have hL:l ≤ k+c:=by dsimp[l];omega
  have hL':l+1 ≤ k+a+2:=by dsimp[l];omega
  have hS':2^l∣σ 1 m:=(pow_dvd_pow 2 hL).trans hSigD
  have hP':2^(l+1)∣beta154 r p q*m.totient:=by
    apply (pow_dvd_pow 2 hL').trans
    rw[show k+a+2=2+(k+a) by omega,pow_add]
    exact Nat.mul_dvd_mul (by simpa using hB4) hPhi
  have hLeft:2*2^l∣(r-1)*(gamma154 r p q*σ 1 m):=Nat.mul_dvd_mul hR2 (dvd_mul_of_dvd_right hS' _)
  have hRight:2*2^l∣D*W*beta154 r p q*m.totient:=by
    rw[←pow_succ']
    simpa only[mul_assoc] using (dvd_mul_of_dvd_right hP' (D*W))
  have hConst:(r-1)*sigmaCarrier154 r+D*carrier152 r=2*r*C:=by
    dsimp[D,C,dyadicCarrier158,sigmaCarrier154,carrier152]
    zify[hR]
    ring
  have hId:(r-1)*(gamma154 r p q*σ 1 m)=D*W*beta154 r p q*m.totient+2*r*C:=by
    change (r-1)*W*m=beta154 r p q*m.totient+B at hP
    change gamma154 r p q*σ 1 m=D*W^2*m+sigmaCarrier154 r at hS
    change B*W=carrier152 r at hBM
    have I:=congrArg (fun x:ℕ=>D*W*x) hP
    have J:=congrArg (fun x:ℕ=>(r-1)*x) hS
    have K:=congrArg (fun x:ℕ=>D*x) hBM
    nlinarith only[I,J,K,hConst]
  have hDv:2*2^l∣2*(r*C):=by
    have Z:=Nat.dvd_sub hLeft hRight
    rw[hId,Nat.add_sub_cancel_left] at Z
    simpa only[mul_assoc] using Z
  have hRC:2^l∣r*C:=(Nat.mul_dvd_mul_iff_left (by decide:0 < 2)).mp hDv
  exact (hr.coprime_two_left.pow_left l).dvd_of_dvd_mul_left hRC

private def quarticSlope160 (a b:ℕ):ℕ:=b^3+b^2*a+b*a^2+a^3+4*(b+a)+7
private theorem quartic_diff160 (a b:ℕ) (hab:a ≤ b):
    dyadicCarrier158 b=dyadicCarrier158 a+(b-a)*quarticSlope160 a b := by
  unfold dyadicCarrier158 quarticSlope160
  zify[hab]
  ring
private theorem quartic_oddSlope160 {a b:ℕ} (ha:Odd a) (hb:Odd b):Odd (quarticSlope160 a b) := by
  have E1:Even (b^3+b^2*a):=hb.pow.add_odd (hb.pow.mul ha)
  have E2:Even (b*a^2+a^3):=(hb.mul ha.pow).add_odd ha.pow
  have E3:Even (4*(b+a)):=⟨2*(b+a),by ring⟩
  have O:Odd (7:ℕ):=by decide
  unfold quarticSlope160
  rw[show b^3+b^2*a+b*a^2+a^3+4*(b+a)+7=(b^3+b^2*a)+(b*a^2+a^3)+4*(b+a)+7 by ring]
  exact ((E1.add E2).add E3).add_odd O

/-- The carrier has exactly one odd root class modulo every power of
2: its secant factor between odd integers is always odd. -/
theorem dyadic_unique160 {a b k:ℕ} (ha:Odd a) (hb:Odd b)
    (hA:2^k∣dyadicCarrier158 a) (hB:2^k∣dyadicCarrier158 b):
    a≡b [MOD 2^k] := by
  wlog hab:a ≤ b generalizing a b
  · exact (this hb ha hB hA (by omega)).symm
  have E:=quartic_diff160 a b hab
  have I:=Nat.dvd_sub hB hA
  rw[E,Nat.add_sub_cancel_left] at I
  have CP:(2^k).Coprime (quarticSlope160 a b):=(quartic_oddSlope160 ha hb).coprime_two_left.pow_left _
  have J:2^k∣b-a:=CP.dvd_of_dvd_mul_right I
  exact (Nat.modEq_iff_dvd' hab).mpr J

/-- oddRoot160 k represents the odd root modulo 2^(k+1), computed
by its unique Hensel lift. -/
private def oddRoot160:ℕ→ℕ
  | 0 => 1
  | k+1 => let a:=oddRoot160 k; if 2^(k+2)∣dyadicCarrier158 a then a else a+2^(k+1)

private theorem oddRoot_valid160 (k:ℕ):Odd (oddRoot160 k) ∧ oddRoot160 k < 2^(k+1) ∧
    2^(k+1)∣dyadicCarrier158 (oddRoot160 k) := by
  induction k with
  | zero => decide
  | succ k ih => 
    let a:=oddRoot160 k
    let M:=2^(k+1)
    have hM:0 < M:=pow_pos (by decide) _
    have hMe:Even M:=⟨2^k,by dsimp[M];rw[pow_succ'] <;> ring⟩
    obtain ⟨ha,hA,hD⟩:=ih
    change Odd a at ha
    change a < M at hA
    change M∣dyadicCarrier158 a at hD
    have hPow:2^(k+1+1)=2*M:=by dsimp[M];rw[pow_succ']
    rw[oddRoot160,hPow]
    change Odd (if 2*M∣dyadicCarrier158 a then a else a+M) ∧
      (if 2*M∣dyadicCarrier158 a then a else a+M) < 2*M ∧
      2*M∣dyadicCarrier158 (if 2*M∣dyadicCarrier158 a then a else a+M)
    split_ifs with h
    · exact ⟨ha,by omega,h⟩
    · have hOdd:Odd (a+M):=ha.add_even hMe
      refine ⟨hOdd,by omega,?_⟩
      obtain ⟨d,hD'⟩:=hD
      have hd:Odd d:=by
        by_contra hn
        have hEven:Even d:=Nat.not_odd_iff_even.mp hn
        obtain ⟨e,he⟩:=hEven
        apply h
        exact ⟨e,by rw[hD',he];ring⟩
      let c:=quarticSlope160 a (a+M)
      have hc:Odd c:=quartic_oddSlope160 ha hOdd
      obtain ⟨e,he⟩:=hd.add_odd hc
      have E:=quartic_diff160 a (a+M) (by omega)
      rw[Nat.add_sub_cancel_left] at E
      change dyadicCarrier158 (a+M)=dyadicCarrier158 a+M*c at E
      rw[hD',show M*d+M*c=M*(d+c) by ring,he] at E
      exact ⟨e,by rw[E];ring⟩

/-- Explicit exact congruence for every possible carrier exponent. -/
theorem dyadic_root160 {r k:ℕ} (hr:Odd r) (hk:0 < k) (hD:2^k∣dyadicCarrier158 r):
    r % 2^k=oddRoot160 (k-1) := by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  obtain ⟨hO,hL,hRoot⟩:=oddRoot_valid160 j
  have E:=dyadic_unique160 hr hO hD hRoot
  change r%2^(j+1)=oddRoot160 j%2^(j+1) at E
  rw[Nat.mod_eq_of_lt hL] at E
  simpa only[Nat.succ_eq_add_one,Nat.add_sub_cancel] using E

end Pair78

namespace Pair78

/-- The opposite defect bound excludes even an O(sqrt(r)) window for
the larger repeated prime: it must exceed 2r by more than sqrt(r). -/
theorem upper_gap160 {r p q:ℕ} (hR:4096 ≤ r) (hrp:r  <  p) (hpq:p  <  q)
    (hGap:r*(p+q-1)  <  p*q)
    (hLow:2*(r:ℤ)^2*((p:ℤ)+q) < (((p:ℤ)*q-(r:ℤ)*((p:ℤ)+q-1))+1)^2):
    2*r  <  q ∧ r  <  (q-2*r)^2 := by
  let R:ℤ:=r
  let P:ℤ:=p
  let Q:ℤ:=q
  let E:ℤ:=P*Q-R*(P+Q-1)
  let d:ℤ:=Q-2*R
  have hRZ:4096 ≤ R:=by dsimp[R];exact_mod_cast hR
  have hP:R  <  P:=by dsimp[R,P];exact_mod_cast hrp
  have hQ:P  <  Q:=by dsimp[P,Q];exact_mod_cast hpq
  have hE:0  <  E:=by dsimp[E,R,P,Q];zify[show 1 ≤ p+q by omega] at hGap;omega
  have E1:E=(P-R)*(Q-R)-R^2+R:=by dsimp[E];ring
  have hD:0  <  d:=by
    by_contra hn
    have H:P-R ≤ R-1:=by dsimp[d] at hn;omega
    have J:Q-R ≤ R:=by dsimp[d] at hn;omega
    have K:=mul_le_mul H J (show 0 ≤ Q-R by omega) (show 0 ≤ R-1 by omega)
    nlinarith only[K,E1,hE]
  have hQ2:2*r  <  q:=by dsimp[d,Q,R] at hD;exact_mod_cast (show (2:ℤ)*r < q by omega)
  refine ⟨hQ2,?_⟩
  by_contra hn
  have hD2:d^2 ≤ R:=by dsimp[d,Q,R];zify[show 2*r ≤ q by omega] at hn;omega
  have hD64:64*d ≤ R:=by
    by_contra H
    have J:=sq_nonneg (64*d-R)
    have I:=mul_pos (show 0 < 64*d-R by omega) (show 0 < 64*d+R by omega)
    have K:=mul_le_mul_of_nonneg_left hD2 (show 0 ≤ (4096:ℤ) by decide)
    have M:=mul_nonneg (show 0 ≤ R-4096 by omega) (show 0 ≤ R by omega)
    nlinarith only[I,K,M]
  have hProd:(P-R)*(Q-R) ≤ (Q-R)^2:=by
    have H:=mul_le_mul_of_nonneg_right (show P-R ≤ Q-R by omega) (show 0 ≤ Q-R by omega)
    nlinarith only[H]
  have hEUpper:E+1 ≤ 2*R*(d+2):=by
    have J:Q-R=R+d:=by dsimp[d];ring
    rw[J] at hProd E1
    nlinarith only[hProd,E1,hD2,hRZ]
  have hSquare:(E+1)^2 ≤ (2*R*(d+2))^2:=by
    have I:=mul_nonneg (sub_nonneg.mpr hEUpper) (show 0 ≤ 2*R*(d+2)+(E+1) by positivity)
    nlinarith only[I]
  have hDsmall:4*(d+2)^2 ≤ 5*R:=by
    have J:16*d ≤ R/4:=by omega
    nlinarith only[hD2,hD64,hRZ]
  have hScaled:=mul_le_mul_of_nonneg_left hDsmall (sq_nonneg R)
  have hEcap:(E+1)^2 ≤ 5*R^3:=by nlinarith only[hSquare,hScaled]
  change 2*R^2*(P+Q) < (E+1)^2 at hLow
  have hPQ:3*R < P+Q:=by dsimp[d] at hD;omega
  have I:=mul_lt_mul_of_pos_left hPQ (show 0 < 2*R^2 by positivity)
  nlinarith only[I,hLow,hEcap,show 0 ≤ R^3 by positivity]

end Pair78

namespace Pair78

private theorem odd_square_eight160 {a:ℕ} (h:Odd a):a^2%8=1 := by
  have E:=Nat.odd_iff.mp h
  rw[Nat.pow_mod]
  have L:a%8  <  8:=Nat.mod_lt _ (by decide)
  have Q:(a%8)%2=1:=by omega
  generalize he:a%8=t at *
  interval_cases t <;> first | decide | omega

private theorem cofactor_eight160 {u r s p q m:ℕ} (hr:Odd r) (hp:Odd p) (hq:Odd q)
    (hs8:s%8=3) (hu:u=p^2*q^2*m) (hab:u+6=r^2*s):m%8=5 := by
  have hU:u%8=m%8:=by rw[hu,Nat.mul_mod,Nat.mul_mod (p^2) (q^2),odd_square_eight160 hp,odd_square_eight160 hq] <;> simp
  have E: (u+6)%8=3:=by rw[hab,Nat.mul_mod,odd_square_eight160 hr,hs8] <;> decide
  omega

private theorem class_product160 (S:Finset ℕ) (h:∀ t ∈ S,Odd t):
    (∏ t ∈ S,t)≡3^(S.filter fun t=>t%4=3).card [MOD 4] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp[Nat.ModEq]
  | @insert t S ht ih=>
    have I:=ih (fun u hu=>h u (Finset.mem_insert_of_mem hu))
    have htO:=Nat.odd_iff.mp (h t (Finset.mem_insert_self _ _))
    rw[Finset.prod_insert ht,Finset.filter_insert]
    by_cases h3:t%4=3
    · rw[if_pos h3,Finset.card_insert_of_notMem (fun H=>ht (Finset.mem_filter.mp H).1),pow_succ']
      exact (show t≡3 [MOD 4] from h3).mul I
    · rw[if_neg h3]
      have E:t%4=1:=by omega
      have J: t≡1 [MOD 4]:=E
      simpa only[one_mul] using J.mul I

private theorem pow3_four160 (n:ℕ):3^n%4=if n%2=0 then 1 else 3 := by
  induction n with
  | zero => decide
  | succ n ih => 
    rw[pow_succ,Nat.mul_mod,ih]
    by_cases h:n%2=0
    · rw[if_pos h,if_neg (by omega)] <;> decide
    · rw[if_neg h,if_pos (by omega)] <;> decide

/-- The upper partner's prescribed residue forces an even number of
3 mod 4 simple cofactor primes. In a genuine mixed residue class,
the extra dyadic exponent is at least two. -/
theorem class_parity160 {m:ℕ} (hm:m ≠ 0) (ho:Odd m) (he:∀ t ∈ m.primeFactors,m.factorization t=1)
    (h8:m%8=5):Even (threeClass160 m) ∧
      (0  <  oneClass160 m → 0  <  threeClass160 m → 2 ≤ min (threeClass160 m) (oneClass160 m+1)) := by
  have E:=class_product160 m.primeFactors (fun t ht=>ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors ht))
  rw[product156 hm he] at E
  change m%4=3^threeClass160 m%4 at E
  rw[pow3_four160] at E
  have hMod:m%4=1:=by omega
  have hEven:(threeClass160 m)%2=0:=by
    by_contra hn
    rw[if_neg hn,hMod] at E
    omega
  refine ⟨Nat.even_iff.mpr hEven,?_⟩
  intro h1 h3
  omega

end Pair78

namespace Pair78

/-- The lower defect forces a square-root separation of the carrier
quotient from the lower repeated-prime gap. This strengthens B < p−r
uniformly, without a near-gap assumption on q. -/
theorem carrier_gap160 {r p q B:ℕ} (hR:4096 ≤ r) (hrp:r  <  p) (hpq:p  <  q) (hB:0  <  B)
    (hBM:B*(p*q)=carrier152 r) (hGap:r*(p+q-1)  <  p*q)
    (hLow:2*(r:ℤ)^2*((p:ℤ)+q) < (((p:ℤ)*q-(r:ℤ)*((p:ℤ)+q-1))+1)^2):
    2*(B:ℤ) < ((p:ℤ)-r-B)^2 := by
  let R:ℤ:=r
  let P:ℤ:=p
  let Q:ℤ:=q
  let b:ℤ:=B
  let E:ℤ:=P*Q-R*(P+Q-1)
  let d:ℤ:=P-R-b
  have hRZ:4096 ≤ R:=by dsimp[R];exact_mod_cast hR
  have hP:R  <  P:=by dsimp[R,P];exact_mod_cast hrp
  have hQ:P  <  Q:=by dsimp[P,Q];exact_mod_cast hpq
  have hb:0 < b:=by dsimp[b];exact_mod_cast hB
  have hN: b*(P*Q) < R^3:=by
    have H:(B:ℤ)*((p:ℤ)*q)=(carrier152 r:ℤ):=by exact_mod_cast hBM
    have J:(carrier152 r:ℤ) < (r:ℤ)^3:=by exact_mod_cast (carrier_bound158 hR).2
    exact H.trans_lt J
  have hPP:R^2 ≤ P*(P-1):=by
    have I:=mul_le_mul (show R ≤ P by omega) (show R ≤ P-1 by omega) (show 0 ≤ R by omega) (show 0 ≤ P by omega)
    nlinarith only[I]
  have hBQ:b*Q < R*(P-1):=by
    have I:=mul_le_mul_of_nonneg_left hPP (show 0 ≤ R by omega)
    have J:P*(b*Q) < P*(R*(P-1)):=by nlinarith only[I,hN]
    exact lt_of_mul_lt_mul_left J (by omega)
  have hBQ2:b*Q < R^2:=by
    have I:=mul_le_mul_of_nonneg_right (show R ≤ P by omega) (show 0 ≤ b*Q by positivity)
    have J:R*(b*Q) < R*R^2:=by nlinarith only[I,hN]
    exact lt_of_mul_lt_mul_left J (by omega)
  have hEt:E+1 ≤ d*Q:=by dsimp[E,d];nlinarith only[hBQ]
  have hE0:0 < E+1:=by dsimp[E,R,P,Q];zify[show 1 ≤ p+q by omega] at hGap;omega
  have hSq:(E+1)^2 ≤ (d*Q)^2:=by
    have J:=mul_nonneg (sub_nonneg.mpr hEt) (show 0 ≤ d*Q+(E+1) by omega)
    nlinarith only[J]
  change 2*R^2*(P+Q) < (E+1)^2 at hLow
  have I:=mul_pos (show 0 < 2*R^2 by positivity) (show 0 < P by omega)
  have J:Q*(2*R^2) < Q*(d^2*Q):=by nlinarith only[hLow,hSq,I]
  have K:2*R^2 < d^2*Q:=lt_of_mul_lt_mul_left J (by omega)
  change 2*b < d^2
  by_contra hn
  have hD2:d^2 ≤ 2*b:=by omega
  have I':=mul_le_mul_of_nonneg_right hD2 (show 0 ≤ Q by omega)
  nlinarith only[K,I',hBQ2]

end Pair78

namespace Pair78

private def v162 (x:ℕ):ℕ:=x.factorization 2

private theorem v_mul162 {x y:ℕ} (hx:x ≠ 0) (hy:y ≠ 0):
    v162 (x*y)=v162 x+v162 y := by
  simp [v162,Nat.factorization_mul hx hy,Finsupp.add_apply]

private theorem v_odd162 {x:ℕ} (h:Odd x):v162 x=0:=by
  apply Nat.factorization_eq_zero_of_not_dvd
  have H:=Nat.odd_iff.mp h
  omega

private theorem v_two162:v162 2=1:=Nat.prime_two.factorization_self

private theorem v_power162 {x n:ℕ} (hx:x ≠ 0):2^n∣x ↔ n ≤ v162 x :=
  Nat.prime_two.pow_dvd_iff_le_factorization hx

private theorem v_factor162 (x:ℕ)(hx:x ≠ 0):∃ a:ℕ,Odd a ∧ x=2^v162 x*a:=by
  refine ⟨x/2^v162 x,?_,?_⟩
  · apply Nat.odd_iff.mpr
    have H:¬2∣x/2^v162 x:=Nat.not_dvd_ordCompl Nat.prime_two hx
    omega
  · exact (Nat.ordProj_mul_ordCompl_eq_self x 2).symm

private theorem v_exact162 {n a:ℕ}(ha:Odd a):v162 (2^n*a)=n:=by
  rw[v_mul162 (pow_ne_zero _ (by decide)) (by have H:=Nat.odd_iff.mp ha;omega),v_odd162 ha]
  simp[v162,Nat.prime_two.factorization_pow]

private theorem v_add_ne162 {x y:ℕ}(hx:x ≠ 0)(hy:y ≠ 0)(h:v162 x < v162 y):
    v162 (x+y)=v162 x:=by
  obtain ⟨a,ha,E⟩:=v_factor162 x hx
  obtain ⟨b,hb,F⟩:=v_factor162 y hy
  let l:=v162 y-v162 x
  have hl:0 < l:=by dsimp[l];omega
  have G:x+y=2^v162 x*(a+2^l*b):=by
    nth_rw 1 [E,F]
    have K:v162 y=v162 x+l:=by dsimp[l];omega
    conv_lhs => rw[K,pow_add]
    ring
  have hOdd:Odd (a+2^l*b):=by
    have H:2∣2^l:=(pow_dvd_pow 2 hl)
    obtain ⟨c,hc⟩:=H
    rw[hc]
    have M:=Nat.odd_iff.mp ha
    apply Nat.odd_iff.mpr
    simp [Nat.add_mod,Nat.mul_mod,M]
  calc
    v162 (x+y)=v162 (2^v162 x*(a+2^l*b)):=congrArg v162 G
    _=v162 x:=v_exact162 hOdd

private theorem v_add_eq162 {x y:ℕ}(hx:x ≠ 0)(hy:y ≠ 0)(h:v162 x=v162 y):
    v162 x < v162 (x+y):=by
  obtain ⟨a,ha,E⟩:=v_factor162 x hx
  obtain ⟨b,hb,F⟩:=v_factor162 y hy
  have G:x+y=2^v162 x*(a+b):=by
    nth_rw 1 [E,F]
    rw[h]
    ring
  have H:2∣a+b:=by
    have I:=Nat.odd_iff.mp ha
    have J:=Nat.odd_iff.mp hb
    omega
  have D:2^(v162 x+1)∣x+y:=by
    rw[G,pow_succ]
    exact Nat.mul_dvd_mul (dvd_refl _) H
  have V:=(v_power162 (show x+y ≠ 0 by omega)).mp D
  omega

private theorem v_difference162 {x y z:ℕ}(hx:x ≠ 0)(hy:y ≠ 0)(hz:z ≠ 0)(h:x=y+z):
    (v162 x ≠ v162 y → v162 z=min (v162 x) (v162 y)) ∧
    (v162 x=v162 y → v162 x < v162 z):=by
  rcases lt_trichotomy (v162 y) (v162 z) with L|E|G
  · have H:v162 x=v162 y:=by rw[h];exact v_add_ne162 hy hz L
    exact ⟨fun N=>False.elim (N H),fun _=>by omega⟩
  · have H:v162 y < v162 x:=by rw[h];exact v_add_eq162 hy hz E
    exact ⟨fun _=>by omega,fun Q=>by omega⟩
  · have H:v162 x=v162 z:=by rw[h,add_comm];exact v_add_ne162 hz hy G
    exact ⟨fun _=>by omega,fun Q=>by omega⟩

private theorem v_moments162 {m:ℕ}(hm:m ≠ 0)
    (he:∀ t ∈ m.primeFactors,m.factorization t=1):
    v162 m.totient=(∑ t ∈ m.primeFactors,v162 (t-1)) ∧
    v162 (σ 1 m)=(∑ t ∈ m.primeFactors,v162 (t+1)):=by
  obtain ⟨hP,hS⟩:=squarefree_moments154 hm he
  constructor
  · rw[hP];exact Nat.factorization_prod_apply (fun t ht=>by have P:=(Nat.prime_of_mem_primeFactors ht).two_le;omega)
  · rw[hS];exact Nat.factorization_prod_apply (fun t ht=>by omega)

private theorem v_carrier_id162 {r p q m B:ℕ}(hR:1 ≤ r)
    (hBM:B*(p*q)=carrier152 r)
    (hP:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hS:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r):
    (r-1)*(gamma154 r p q*σ 1 m)=(r^2+r+1)*(p*q)*beta154 r p q*m.totient+2*r*dyadicCarrier158 r:=by
  let W:=p*q
  let D:=r^2+r+1
  let C:=dyadicCarrier158 r
  have hConst:(r-1)*sigmaCarrier154 r+D*carrier152 r=2*r*C:=by
    dsimp[D,C,dyadicCarrier158,sigmaCarrier154,carrier152]
    zify[hR]
    ring
  change (r-1)*W*m=beta154 r p q*m.totient+B at hP
  change gamma154 r p q*σ 1 m=D*W^2*m+sigmaCarrier154 r at hS
  change B*W=carrier152 r at hBM
  have I:=congrArg (fun x:ℕ=>D*W*x) hP
  have J:=congrArg (fun x:ℕ=>(r-1)*x) hS
  have K:=congrArg (fun x:ℕ=>D*x) hBM
  change (r-1)*(gamma154 r p q*σ 1 m)=D*W*beta154 r p q*m.totient+2*r*C
  nlinarith only[I,J,K,hConst]

end Pair78

namespace Pair78

private theorem v_one162 {x:ℕ}(hx:x%4=2):v162 x=1:=by
  have E:x=2*(x/2):=by omega
  have O:Odd (x/2):=Nat.odd_iff.mpr (by omega)
  calc
    v162 x=v162 (2^1*(x/2)):=by rw[pow_one,←E]
    _=1:=v_exact162 O

private theorem odd_quad162 {x:ℕ}(h:Odd x):Odd (x^2+x+1):=by
  have H:=Nat.odd_iff.mp h
  apply Nat.odd_iff.mpr
  simp [Nat.add_mod,Nat.pow_mod,H]

private theorem v_carrier162 {r p q m B:ℕ}(hr4:r%4=3)(hp:Odd p)(hq:Odd q)
    (hp1:1 < p)(hq1:1 < q)(hm:m ≠ 0)
    (hBM:B*(p*q)=carrier152 r)
    (hP:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hS:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r):
    let a:=v162 m.totient
    let c:=v162 (σ 1 m)
    let b:=v162 (p-1)+v162 (q-1)
    (c+1≠b+a → v162 (dyadicCarrier158 r)=min c (b+a-1)) ∧
    (c+1=b+a → c < v162 (dyadicCarrier158 r)) := by
  dsimp only
  have hr:Odd r:=Nat.odd_iff.mpr (by omega)
  have hr1:1 ≤ r:=by omega
  have hRp:0 < r:=by omega
  have hRr:0 < r-1:=by omega
  have hPhi:0 < m.totient:=Nat.totient_pos.mpr (by omega)
  have hSig:0 < σ 1 m:=sigma_pos _ _ hm
  let D:=r^2+r+1
  let W:=p*q
  let β:=beta154 r p q
  let γ:=gamma154 r p q
  let F:=dyadicCarrier158 r
  have hDo:Odd D:=odd_quad162 hr
  have hWo:Odd W:=hp.mul hq
  have hGo:Odd γ:=by unfold γ gamma154;exact (hr.pow : Odd (r^2)).mul ((odd_quad162 hp).mul (odd_quad162 hq))
  have hGp:0 < γ:=by have J:=Nat.odd_iff.mp hGo;omega
  have hDWp:0 < D*W:=by have J:=Nat.odd_iff.mp (hDo.mul hWo);omega
  have hBp:0 < β:=by unfold β beta154;exact Nat.mul_pos (Nat.mul_pos hRp (by omega)) (by omega)
  have hFp:0 < F:=by unfold F dyadicCarrier158; omega
  have hBeta:v162 β=v162 (p-1)+v162 (q-1):=by
    unfold β beta154
    rw[v_mul162 (Nat.mul_ne_zero (by omega) (by omega)) (by omega),v_mul162 (by omega) (by omega),v_odd162 hr,zero_add]
  have hB2:2 ≤ v162 β:=by
    have I:2∣p-1:=by have J:=Nat.odd_iff.mp hp;omega
    have J:2∣q-1:=by have H:=Nat.odd_iff.mp hq;omega
    have K:(2:ℕ)^1∣p-1:=by simpa using I
    have L:(2:ℕ)^1∣q-1:=by simpa using J
    have K':=(v_power162 (show p-1≠0 by omega)).mp K
    have L':=(v_power162 (show q-1≠0 by omega)).mp L
    omega
  have hL:v162 ((r-1)*(γ*σ 1 m))=1+v162 (σ 1 m):=by
    rw[v_mul162 (by omega) (Nat.mul_ne_zero (by omega) (by omega)),
      v_mul162 (by have G:=Nat.odd_iff.mp hGo;omega) (by omega),
      v_one162 (by omega),v_odd162 hGo,zero_add]
  have hRt:v162 (D*W*β*m.totient)=v162 β+v162 m.totient:=by
    have hDW:Odd (D*W):=hDo.mul hWo
    rw[v_mul162 (Nat.mul_ne_zero (by omega) (by omega)) (by omega),v_mul162 (by omega) (by omega),v_odd162 hDW,zero_add]
  have hF:v162 (2*r*F)=1+v162 F:=by
    rw[v_mul162 (by positivity) (by omega),v_mul162 (by decide) (by omega),v_two162,v_odd162 hr,add_zero]
  have hId: (r-1)*(γ*σ 1 m)=D*W*β*m.totient+2*r*F:=v_carrier_id162 hr1 hBM hP hS
  have hDiff:=v_difference162 (show (r-1)*(γ*σ 1 m) ≠ 0 from Nat.mul_ne_zero (by omega) (Nat.mul_ne_zero (by omega) (by omega)))
    (show D*W*β*m.totient ≠ 0 from Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega))
    (show 2*r*F ≠ 0 from Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) (by omega)) (by omega)) hId
  rw[hL,hRt,hF,hBeta] at hDiff
  constructor
  · intro hn
    have N:1+v162 (σ 1 m) ≠ v162 (p-1)+v162 (q-1)+v162 m.totient:=by omega
    have E:=hDiff.1 N
    change v162 F=min (v162 (σ 1 m)) (v162 (p-1)+v162 (q-1)+v162 m.totient-1)
    omega
  · intro he
    have E:=hDiff.2 (by omega)
    change v162 (σ 1 m) < v162 F
    omega

end Pair78

namespace Pair78

private theorem all_one162 {m:ℕ}(ho:Odd m)(hc:threeClass160 m=0):
    ∀ t ∈ m.primeFactors,t%4=1:=by
  intro t ht
  have H:=Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors ht))
  by_contra hn
  have E:t%4=3:=by omega
  have T:t∈m.primeFactors.filter (fun t=>t%4=3):=Finset.mem_filter.mpr ⟨ht,E⟩
  have P:0<threeClass160 m:=Finset.card_pos.mpr ⟨t,T⟩
  omega

private theorem sigma_allone162 {m:ℕ}(hm:m ≠ 0)(ho:Odd m)
    (he:∀ t ∈ m.primeFactors,m.factorization t=1)(hc:threeClass160 m=0):
    v162 (σ 1 m)=m.primeFactors.card:=by
  rw[(v_moments162 hm he).2]
  have H:=all_one162 ho hc
  calc
    (∑ t ∈ m.primeFactors,v162 (t+1))=∑ t ∈ m.primeFactors,1:=by
      apply Finset.sum_congr rfl
      intro t ht
      exact v_one162 (by have E:=H t ht;omega)
    _=m.primeFactors.card:=by simp

private theorem v_carrier_min162 {r p q m B:ℕ}(hr4:r%4=3)(hp:Odd p)(hq:Odd q)
    (hp1:1 < p)(hq1:1 < q)(hm:m ≠ 0)(ho:Odd m)
    (he:∀ t ∈ m.primeFactors,m.factorization t=1)
    (hBM:B*(p*q)=carrier152 r)
    (hP:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hS:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r):
    v162 (dyadicCarrier158 r)=m.primeFactors.card ↔ threeClass160 m=0:=by
  have hR:1 ≤ r:=by omega
  have hr:Odd r:=Nat.odd_iff.mpr (by omega)
  have hF:dyadicCarrier158 r≠0:=by unfold dyadicCarrier158;omega
  have hM:m.totient≠0:=by have P:=Nat.totient_pos.mpr (show 0 < m by omega);omega
  have ⟨hPhi,hSig,hCount⟩:=dyadic_moments160 hm ho he
  have hA: m.primeFactors.card+oneClass160 m ≤ v162 m.totient:=(v_power162 hM).mp hPhi
  have hB (x:ℕ)(hx:Odd x)(hx1:1 < x):1 ≤ v162 (x-1):=by
    apply (v_power162 (show x-1≠0 by omega)).mp
    rw[pow_one]
    have H:=Nat.odd_iff.mp hx
    omega
  have hBp:=hB p hp hp1
  have hBq:=hB q hq hq1
  constructor
  · intro E
    by_contra hn
    have H:=weighted_carrier160 hr hp hq hR hm ho he hBM hP hS
    have K:=(v_power162 hF).mp H
    omega
  · intro E
    have C:=sigma_allone162 hm ho he E
    have H:=(v_carrier162 hr4 hp hq hp1 hq1 hm hBM hP hS).1
    have N:v162 (σ 1 m)+1 ≠ v162 (p-1)+v162 (q-1)+v162 m.totient:=by omega
    rw[H N,C]
    omega

end Pair78

namespace Pair78

private theorem prod_one_four162 (S:Finset ℕ)(h:∀ t ∈ S,t%4=1):
    (∏ t ∈ S,t)%4=1:=by
  classical
  induction S using Finset.induction_on with
  | empty=>decide
  | @insert t S ht ih=>
    rw[Finset.prod_insert ht,Nat.mul_mod,h t (Finset.mem_insert_self _ _),
       ih (fun u hu=>h u (Finset.mem_insert_of_mem hu))]

private theorem half_product162 (S:Finset ℕ)(h:∀ t ∈ S,t%4=1):
    (∏ t ∈ S,(t+1))=2^S.card*(∏ t ∈ S,(t+1)/2) ∧
    ((∏ t ∈ S,t)+1)%8=2*((∏ t ∈ S,(t+1)/2)%4):=by
  classical
  induction S using Finset.induction_on with
  |empty=>simp
  |@insert t S ht ih=>
    have hT:=h t (Finset.mem_insert_self _ _)
    obtain ⟨I,J⟩:=ih (fun u hu=>h u (Finset.mem_insert_of_mem hu))
    constructor
    · rw[Finset.prod_insert ht,Finset.card_insert_of_notMem ht,pow_succ,Finset.prod_insert ht,I]
      have E:t+1=2*((t+1)/2):=by omega
      nth_rw 1 [E]
      ring
    · rw[Finset.prod_insert ht,Finset.prod_insert ht]
      let A:=∏ u ∈ S,u
      let C:=∏ u ∈ S,(u+1)/2
      have hA:A%4=1:=prod_one_four162 S (fun u hu=>h u (Finset.mem_insert_of_mem hu))
      change (A+1)%8=2*(C%4) at J
      change ((t*A)+1)%8=2*(((t+1)/2*C)%4)
      have hT8:t%8=1 ∨ t%8=5:=by omega
      have hA8:A%8=1 ∨ A%8=5:=by omega
      have hH:(t+1)/2%4=(t%8+1)/2:=by omega
      have hK:C%4=(A%8+1)/2:=by omega
      rw[Nat.add_mod (t*A) 1 8,Nat.mul_mod t A 8,Nat.mul_mod ((t+1)/2) C 4]
      rw[hH,hK]
      rcases hT8 with e|e <;> rcases hA8 with f|f <;> rw[e,f] <;> decide

private theorem sigma_quotient162 {m:ℕ}(hm:m ≠ 0)(ho:Odd m)
    (he:∀ t ∈ m.primeFactors,m.factorization t=1)(hc:threeClass160 m=0)(h8:m%8=5):
    σ 1 m=2^m.primeFactors.card*(∏ t ∈ m.primeFactors,(t+1)/2) ∧
    (∏ t ∈ m.primeFactors,(t+1)/2)%4=3:=by
  have H:=half_product162 m.primeFactors (all_one162 ho hc)
  rw[product156 hm he] at H
  rw[(squarefree_moments154 hm he).2]
  exact ⟨H.1,by omega⟩

end Pair78

namespace Pair78

private theorem quad_mod_four162 {x:ℕ}(hx:Odd x):(x^2+x+1)%4=(x+2)%4:=by
  have E:x%4=1 ∨ x%4=3:=by have J:=Nat.odd_iff.mp hx;omega
  rw[Nat.add_mod (x^2+x) 1 4,Nat.add_mod (x^2) x 4,Nat.pow_mod,Nat.add_mod x 2 4]
  rcases E with H|H <;> rw[H] <;> decide

private theorem gamma_mod_four162 {r p q:ℕ}(hr:Odd r)(hp:Odd p)(hq:Odd q):
    gamma154 r p q%4=(p*q)%4:=by
  unfold gamma154
  rw[Nat.mul_mod (r^2) _ 4,Nat.mul_mod (p^2+p+1) (q^2+q+1) 4,Nat.pow_mod,
    quad_mod_four162 hp,quad_mod_four162 hq,Nat.add_mod p 2 4,Nat.add_mod q 2 4,Nat.mul_mod p q 4]
  have E:r%4=1 ∨ r%4=3:=by have H:=Nat.odd_iff.mp hr;omega
  have P:p%4=1 ∨ p%4=3:=by have H:=Nat.odd_iff.mp hp;omega
  have Q:q%4=1 ∨ q%4=3:=by have H:=Nat.odd_iff.mp hq;omega
  rcases E with E|E <;> rcases P with P|P <;> rcases Q with Q|Q <;> rw[E,P,Q] <;> decide

private theorem root_mod_eight162 {r:ℕ}(hr:Odd r)(h:8∣dyadicCarrier158 r):r%8=3:=by
  have E:dyadicCarrier158 r%8=0:=Nat.mod_eq_zero_of_dvd h
  unfold dyadicCarrier158 at E
  rw[Nat.add_mod _ 6 8,Nat.add_mod (r^4+4*r^2) (7*r) 8,
    Nat.add_mod (r^4) (4*r^2) 8,Nat.mul_mod 4 (r^2) 8,Nat.mul_mod 7 r 8,
    Nat.pow_mod r 4 8,Nat.pow_mod r 2 8] at E
  have O:=Nat.odd_iff.mp hr
  have T:r%8=1 ∨ r%8=3 ∨ r%8=5 ∨ r%8=7:=by omega
  rcases T with T|T|T|T <;> rw[T] at E <;> norm_num at E <;> omega

private theorem quotient_carrier162 {r p q m B:ℕ}(hr4:r%4=3)(hp:Odd p)(hq:Odd q)
    (hp1:1 < p)(hq1:1 < q)(hm:m ≠ 0)(ho:Odd m)(hk:3 ≤ m.primeFactors.card)
    (he:∀ t ∈ m.primeFactors,m.factorization t=1)(h0:threeClass160 m=0)(h8:m%8=5)
    (hBM:B*(p*q)=carrier152 r)
    (hP:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hS:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r):
    (dyadicCarrier158 r/2^m.primeFactors.card)%4=(p*q)%4:=by
  let k:=m.primeFactors.card
  let C:=dyadicCarrier158 r
  let γ:=gamma154 r p q
  let β:=beta154 r p q
  let W:=p*q
  let D:=r^2+r+1
  let Q:=∏ t ∈ m.primeFactors,(t+1)/2
  let Z:=C/2^k
  let R:=(r-1)/2
  have hr:Odd r:=Nat.odd_iff.mpr (by omega)
  have hc:C≠0:=by unfold C dyadicCarrier158;omega
  have hv:v162 C=k:=(v_carrier_min162 hr4 hp hq hp1 hq1 hm ho he hBM hP hS).2 h0
  have hC:2^k∣C:=(v_power162 hc).mpr (by omega)
  have hCZ:C=2^k*Z:=(Nat.mul_div_cancel' hC).symm
  have h8C:8∣C:=by
    have H:(2:ℕ)^3∣2^k:=pow_dvd_pow 2 hk
    exact H.trans hC
  have hR8:r%8=3:=root_mod_eight162 hr h8C
  have hR4:R%4=1:=by dsimp[R];omega
  have hR:r-1=2*R:=by dsimp[R];omega
  have ⟨hQ,hQ4⟩:=sigma_quotient162 hm ho he h0 h8
  change σ 1 m=2^k*Q at hQ
  change Q%4=3 at hQ4
  have ⟨hPh,hSig,hCount⟩:=dyadic_moments160 hm ho he
  have hP2:2^(k+k)∣m.totient:=by
    have E:oneClass160 m=k:=by omega
    simpa only[E] using hPh
  have hBp:4∣β:=by
    have I:2∣p-1:=by have H:=Nat.odd_iff.mp hp;omega
    have J:2∣q-1:=by have H:=Nat.odd_iff.mp hq;omega
    unfold β beta154
    rw[mul_assoc]
    exact dvd_mul_of_dvd_right (by simpa using Nat.mul_dvd_mul I J) _
  have hBig:2^(k+3)∣D*W*β*m.totient:=by
    have I:2^(k+3)∣2^(2+(k+k)):=pow_dvd_pow 2 (by omega)
    apply I.trans
    rw[pow_add]
    have J:2^2*2^(k+k)∣β*m.totient:=Nat.mul_dvd_mul (by simpa using hBp) hP2
    simpa only[mul_assoc] using (dvd_mul_of_dvd_right J (D*W))
  obtain ⟨T,hT⟩:=hBig
  have hId:(r-1)*(γ*σ 1 m)=D*W*β*m.totient+2*r*C:=v_carrier_id162 (by omega) hBM hP hS
  rw[hR,hQ,hT,hCZ,show k+3=k+1+2 by omega,pow_add (2:ℕ) (k+1) 2,pow_succ (2:ℕ) k] at hId
  have hEq:2^k*2*(R*γ*Q)=2^k*2*(4*T+r*Z):=by
    nlinarith only[hId]
  have hE:R*γ*Q=4*T+r*Z:=Nat.eq_of_mul_eq_mul_left (by positivity) hEq
  have hMod:=congrArg (fun x:ℕ=>x%4) hE
  have hG:γ%4=W%4:=gamma_mod_four162 hr hp hq
  have hW:Odd W:=hp.mul hq
  have hW4:W%4=1 ∨ W%4=3:=by have H:=Nat.odd_iff.mp hW;omega
  rw[Nat.mul_mod (R*γ) Q 4,Nat.mul_mod R γ 4,hR4,hG,hQ4,
    Nat.add_mod (4*T) (r*Z) 4,Nat.mul_mod 4 T 4,Nat.mul_mod r Z 4,hr4] at hMod
  change Z%4=W%4
  rcases hW4 with e|e <;> rw[e] at hMod ⊢ <;> omega

end Pair78

namespace Pair78

private def ExactExtra162 (r p q m:ℕ):Prop :=
  let k:=m.primeFactors.card
  let a:=v162 m.totient
  let c:=v162 (σ 1 m)
  let b:=v162 (p-1)+v162 (q-1)
  let f:=v162 (dyadicCarrier158 r)
  a=(∑ t ∈ m.primeFactors,v162 (t-1)) ∧
  c=(∑ t ∈ m.primeFactors,v162 (t+1)) ∧
  (c+1≠b+a → f=min c (b+a-1)) ∧
  (c+1=b+a → c < f) ∧
  (f=k ↔ threeClass160 m=0) ∧
  (threeClass160 m=0 → (dyadicCarrier158 r/2^k)%4=(p*q)%4) ∧
  r%2^f=oddRoot160 (f-1) ∧
  ¬2^(f+1)∣dyadicCarrier158 r ∧
  f < 4*Nat.clog 2 r+2

private theorem exact_extra162 {r p q m B:ℕ}(hr4:r%4=3)(hp:Odd p)(hq:Odd q)
    (hR:4096 ≤ r)(hp1:1 < p)(hq1:1 < q)(hm:m ≠ 0)(ho:Odd m)(hk:3 ≤ m.primeFactors.card)
    (he:∀ t ∈ m.primeFactors,m.factorization t=1)(h8:m%8=5)
    (hBM:B*(p*q)=carrier152 r)
    (hP:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hS:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r):
    ExactExtra162 r p q m:=by
  have hr:Odd r:=Nat.odd_iff.mpr (by omega)
  have hc:dyadicCarrier158 r≠0:=by unfold dyadicCarrier158;omega
  have H:=v_carrier162 hr4 hp hq hp1 hq1 hm hBM hP hS
  have M:=v_moments162 hm he
  have C:=v_carrier_min162 hr4 hp hq hp1 hq1 hm ho he hBM hP hS
  have hD:2^v162 (dyadicCarrier158 r)∣dyadicCarrier158 r:=(v_power162 hc).mpr le_rfl
  have hMax:¬2^(v162 (dyadicCarrier158 r)+1)∣dyadicCarrier158 r:=by
    intro I
    have J:=(v_power162 hc).mp I
    omega
  have hK:=weighted_carrier160 hr hp hq (by omega) hm ho he hBM hP hS
  have hV:=(v_power162 hc).mp hK
  have hRoot:=dyadic_root160 hr (show 0 < v162 (dyadicCarrier158 r) by omega) hD
  have hLog:=dyadic_log158 hR hD
  exact ⟨M.1,M.2,H.1,H.2,C,fun h0=>quotient_carrier162 hr4 hp hq hp1 hq1 hm ho hk he h0 h8 hBM hP hS,hRoot,hMax,hLog⟩

end Pair78

namespace Pair78

private theorem prime_three164 {p:ℕ}(hp:p.Prime)(h:3 < p):p%3≠0:=by
  intro E
  have I:=Nat.dvd_of_mod_eq_zero E
  rcases (Nat.dvd_prime hp).mp I with H|H <;> omega

private theorem mod_three_cases164 {x:ℕ}(h:x%3≠0):
    (x:ZMod 3)=1 ∨ (x:ZMod 3)=2:=by
  have E:x%3=1 ∨ x%3=2:=by omega
  rcases E with I|I
  · left;exact (ZMod.natCast_eq_natCast_iff' x 1 3).mpr I
  · right;exact (ZMod.natCast_eq_natCast_iff' x 2 3).mpr I

private theorem cofactor_three_residues164 {r p q m B:ℕ}
    (hr:r.Prime)(hp:p.Prime)(hq:q.Prime)(hR:4096 ≤ r)(hrp:r < p)(hpq:p < q)
    (hm:m ≠ 0)(he:∀ t ∈ m.primeFactors,m.factorization t=1)
    (hSep:∀ t ∈ m.primeFactors,7*r < t)
    (hS:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r):
    p%3=2 ∧ q%3=2 ∧ (∀ t ∈ m.primeFactors,t%3=1) ∧
    ¬3∣gamma154 r p q*σ 1 m:=by
  have hr0:=prime_three164 hr (by omega)
  have hp0:=prime_three164 hp (by omega)
  have hq0:=prime_three164 hq (by omega)
  have hm0:¬3∣m:=by
    intro H
    have I:3∈m.primeFactors:=Nat.mem_primeFactors.mpr ⟨by decide,H,hm⟩
    have J:=hSep 3 I
    omega
  have hmz:(m:ZMod 3)≠0:=fun H=>hm0 ((ZMod.natCast_eq_zero_iff m 3).mp H)
  have hWsq:(((p:ZMod 3)*q)^2)=1:=by
    rcases mod_three_cases164 hp0 with P|P <;> rcases mod_three_cases164 hq0 with Q|Q <;> rw[P,Q] <;> decide
  have hNon:¬3∣gamma154 r p q*σ 1 m:=by
    intro H
    have E: ((gamma154 r p q*σ 1 m:ℕ):ZMod 3)=0:=(ZMod.natCast_eq_zero_iff _ 3).mpr H
    rw[hS] at E
    unfold sigmaCarrier154 at E
    push_cast at E
    rw[hWsq] at E
    rcases mod_three_cases164 hr0 with R|R
    · rw[R] at E
      norm_num at E
      rw[show (3:ZMod 3)=0 by decide,zero_mul,zero_add,show (17:ZMod 3)=2 by decide] at E
      exact (by decide:(2:ZMod 3)≠0) E
    · rw[R] at E
      norm_num at E
      rw[show (7:ZMod 3)=1 by decide,one_mul,show (54:ZMod 3)=0 by decide,add_zero] at E
      exact hmz E
  have hQuad (t:ℕ)(ht:t%3≠0)(hD:t^2+t+1∣gamma154 r p q*σ 1 m):t%3=2:=by
    by_contra hn
    have E:t%3=1:=by omega
    have I:((t:ZMod 3)^2+t+1)=0:=by
      have J:(t:ZMod 3)=1:=(ZMod.natCast_eq_natCast_iff' t 1 3).mpr E
      rw[J];decide
    have D:3∣t^2+t+1:=(ZMod.natCast_eq_zero_iff _ 3).mp (by push_cast;exact I)
    exact hNon (D.trans hD)
  have hPr:p%3=2:=hQuad p hp0 (by unfold gamma154;exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _)
  have hQr:q%3=2:=hQuad q hq0 (by unfold gamma154;exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _)
  have hT (t:ℕ)(ht:t ∈ m.primeFactors):t%3=1:=by
    have hT0:=prime_three164 (Nat.prime_of_mem_primeFactors ht) (by have I:=hSep t ht;omega)
    by_contra hn
    have D:3∣t+1:=by omega
    have J:t+1∣σ 1 m:=by rw[(squarefree_moments154 hm he).2];exact Finset.dvd_prod_of_mem _ ht
    exact hNon (dvd_mul_of_dvd_right (D.trans J) _)
  exact ⟨hPr,hQr,hT,hNon⟩

private theorem cofactor_mod_three164 {m:ℕ}(hm:m ≠ 0)
    (he:∀ t ∈ m.primeFactors,m.factorization t=1)
    (hT:∀ t ∈ m.primeFactors,t%3=1):
    m%3=1 ∧ (σ 1 m)%3=2^m.primeFactors.card%3 ∧
      3^m.primeFactors.card∣m.totient:=by
  have P:(m:ZMod 3)=1:=by
    rw[←product156 hm he,Nat.cast_prod]
    have I (t:ℕ)(ht:t ∈ m.primeFactors):(t:ZMod 3)=1:=(ZMod.natCast_eq_natCast_iff' t 1 3).mpr (hT t ht)
    rw[Finset.prod_congr rfl I]
    simp
  have S:((σ 1 m:ℕ):ZMod 3)=((2:ZMod 3)^m.primeFactors.card):=by
    rw[(squarefree_moments154 hm he).2,Nat.cast_prod]
    have I (t:ℕ)(ht:t ∈ m.primeFactors):((t+1:ℕ):ZMod 3)=2:=by
      have E:(t:ZMod 3)=1:=(ZMod.natCast_eq_natCast_iff' t 1 3).mpr (hT t ht)
      push_cast;rw[E];decide
    rw[Finset.prod_congr rfl I,Finset.prod_const]
  refine ⟨(ZMod.natCast_eq_natCast_iff' m 1 3).mp P,?_,?_⟩
  · apply (ZMod.natCast_eq_natCast_iff' _ _ 3).mp
    push_cast
    exact S
  · rw[(squarefree_moments154 hm he).1]
    have D: (∏ t ∈ m.primeFactors,(3:ℕ))∣∏ t ∈ m.primeFactors,(t-1):=
      Finset.prod_dvd_prod_of_dvd _ _ (fun t ht=>by have E:=hT t ht;omega)
    simpa only[Finset.prod_const] using D

/-- Eliminate r ≡ 1 mod3 in the normalized two-square sector using
the carrier modulo 9. -/
private theorem r_three164 {r p q m B:ℕ}(hR:1 ≤ r)(hr0:r%3≠0)
    (hp:p%3=2)(hq:q%3=2)(hm:m%3=1)(hPhi:9∣m.totient)
    (hBM:B*(p*q)=carrier152 r)
    (hP:(r-1)*(p*q)*m=beta154 r p q*m.totient+B):
    r%3=2:=by
  let W:=p*q
  have hW3:W%3=1:=by dsimp[W];rw[Nat.mul_mod,hp,hq]
  by_contra hn
  have hr:r%3=1:=by omega
  have E:(r-1)*W^2*m=carrier152 r+W*beta154 r p q*m.totient:=by
    change B*W=carrier152 r at hBM
    change (r-1)*W*m=beta154 r p q*m.totient+B at hP
    have I:=congrArg (fun x:ℕ=>W*x) hP
    nlinarith only[I,hBM]
  have hMod:((r:ZMod 9)-1)*(W:ZMod 9)^2*m=(r:ZMod 9)^2*((r:ZMod 9)-1)+6*r+6:=by
    have I:=congrArg (fun x:ℕ=>(x:ZMod 9)) E
    unfold carrier152 at I
    push_cast [Nat.cast_sub hR] at I
    rw[(ZMod.natCast_eq_zero_iff _ 9).mpr hPhi,mul_zero,add_zero] at I
    exact I
  have hR3:r%9=1 ∨ r%9=4 ∨ r%9=7:=by omega
  have hW9:W%9=1 ∨ W%9=4 ∨ W%9=7:=by omega
  have hM9:m%9=1 ∨ m%9=4 ∨ m%9=7:=by omega
  rw[←ZMod.natCast_mod r 9,←ZMod.natCast_mod W 9,←ZMod.natCast_mod m 9] at hMod
  rcases hR3 with R|R|R <;> rcases hW9 with W'|W'|W' <;> rcases hM9 with M|M|M <;>
    rw[R,W',M] at hMod <;> revert hMod <;> decide

private theorem two_pow_three164 (k:ℕ):2^k%3=if Even k then 1 else 2 := by
  induction k with
  | zero=>decide
  | succ k ih=>
    rw[pow_succ,Nat.mul_mod,ih]
    by_cases h:Even k
    · have hNext:¬Even (k+1):=by rw[Nat.even_iff];have H:=Nat.even_iff.mp h;omega
      rw[if_pos h,if_neg hNext] <;> decide
    · have hNext:Even (k+1):=by rw[Nat.even_iff];have H:¬k%2=0:=fun J=>h (Nat.even_iff.mpr J);omega
      rw[if_neg h,if_pos hNext] <;> decide

private theorem even_support164 {r p q m:ℕ}(hr:r%3=2)(hp:p%3=2)(hq:q%3=2)
    (hm:m%3=1)(hSig:(σ 1 m)%3=2^m.primeFactors.card%3)
    (hS:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r):
    Even m.primeFactors.card:=by
  have E:=congrArg (fun x:ℕ=>(x:ZMod 3)) hS
  unfold gamma154 sigmaCarrier154 at E
  push_cast at E
  have R:(r:ZMod 3)=2:=(ZMod.natCast_eq_natCast_iff' r 2 3).mpr hr
  have P:(p:ZMod 3)=2:=(ZMod.natCast_eq_natCast_iff' p 2 3).mpr hp
  have Q:(q:ZMod 3)=2:=(ZMod.natCast_eq_natCast_iff' q 2 3).mpr hq
  have M:(m:ZMod 3)=1:=(ZMod.natCast_eq_natCast_iff' m 1 3).mpr hm
  rw[R,P,Q,M] at E
  norm_num at E
  rw[show (196:ZMod 3)=1 by decide,one_mul,show (166:ZMod 3)=1 by decide] at E
  have F:(σ 1 m)%3=1:=(ZMod.natCast_eq_natCast_iff' _ 1 3).mp E
  rw[two_pow_three164] at hSig
  by_contra hn
  rw[if_neg hn] at hSig
  omega

end Pair78

namespace Pair78

private theorem cast_nine164 {x a:ℕ}(h:x%9=a%9):(x:ZMod 9)=(a:ZMod 9):=
  (ZMod.natCast_eq_natCast_iff' x a 9).mpr h

private theorem prod_three164 (T:Finset ℕ)(h:∀ t ∈ T,t%3=1):
    (∏ t ∈ T,t)%3=1:=by
  classical
  induction T using Finset.induction_on with
  |empty=>decide
  |@insert t T ht ih=>
    rw[Finset.prod_insert ht,Nat.mul_mod,h t (Finset.mem_insert_self _ _),
      ih (fun u hu=>h u (Finset.mem_insert_of_mem hu))]

private theorem pair_nine164 {x y:ℕ}(hx:x%3=1)(hy:y%3=1):
    ((x:ZMod 9)+1)*((y:ZMod 9)+1)=2*((x:ZMod 9)*y+1):=by
  have E:x%9=1 ∨ x%9=4 ∨ x%9=7:=by omega
  have F:y%9=1 ∨ y%9=4 ∨ y%9=7:=by omega
  rw[←ZMod.natCast_mod x 9,←ZMod.natCast_mod y 9]
  rcases E with I|I|I <;> rcases F with J|J|J <;> rw[I,J] <;> decide

/-- For an all-one mod 3 squarefree support, the normalized sigma
moment and the product are linearly tied modulo 9. -/
private theorem sigma_product_nine164 (T:Finset ℕ)(h:∀ t ∈ T,t%3=1):
    (2:ZMod 9)*((∏ t ∈ T,(t+1):ℕ):ZMod 9)=
      2^T.card*(((∏ t ∈ T,t:ℕ):ZMod 9)+1):=by
  classical
  induction T using Finset.induction_on with
  |empty=>simp <;> decide
  |@insert t T ht ih=>
    let A:=∏ u ∈ T,u
    let B:=∏ u ∈ T,(u+1)
    have hMore:=h t (Finset.mem_insert_self _ _)
    have hRest (u:ℕ)(hu:u ∈ T):u%3=1:=h u (Finset.mem_insert_of_mem hu)
    have I:=ih hRest
    change (2:ZMod 9)*(B:ZMod 9)=2^T.card*((A:ZMod 9)+1) at I
    have H:=pair_nine164 hMore (prod_three164 T hRest)
    rw[Finset.prod_insert ht,Finset.prod_insert ht,Finset.card_insert_of_notMem ht,pow_succ]
    simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    change (2:ZMod 9)*(((t:ZMod 9)+1)*B)=2^T.card*2*((t:ZMod 9)*A+1)
    calc
      _=((t:ZMod 9)+1)*(2*(B:ZMod 9)):=by ring
      _=((t:ZMod 9)+1)*(2^T.card*((A:ZMod 9)+1)):=by rw[I]
      _=2^T.card*(((t:ZMod 9)+1)*((A:ZMod 9)+1)):=by ring
      _=2^T.card*(2*((t:ZMod 9)*A+1)):=by rw[H]
      _=_:=by ring

private theorem squarefree_sigma_nine164 {m:ℕ}(hm:m ≠ 0)
    (he:∀ t ∈ m.primeFactors,m.factorization t=1)
    (hT:∀ t ∈ m.primeFactors,t%3=1):
    (2:ZMod 9)*(σ 1 m:ℕ)=2^m.primeFactors.card*((m:ZMod 9)+1):=by
  have E:=sigma_product_nine164 m.primeFactors hT
  rw[product156 hm he,←(squarefree_moments154 hm he).2] at E
  exact E

private def rNine164 (i:Fin 3):ZMod 9:=(3*(i:ℕ)+2:ℕ)
private def uNine164 (i:Fin 3):ZMod 9:=(3*(i:ℕ)+1:ℕ)

/- Exhaustive nine-residue compatibility of the two exact moments
after eliminating the carrier quotient and the sigma moment. -/
set_option maxHeartbeats 1000000 in
private theorem table_nine164 :
    ∀ i j k l z:Fin 3,
      let r:=rNine164 i
      let p:=rNine164 j
      let q:=rNine164 k
      let m:=uNine164 l
      let a:=uNine164 z
      (r-1)*(p*q)^2*m=r^2*(r-1)+6*r+6 →
      r^2*(p^2+p+1)*(q^2+q+1)*a*(m+1)=
        2*((r^2+r+1)*(p*q)^2*m+(r^4+r^3+3*r^2+6*r+6)) →
      r=2*a:=by decide

private theorem repr_r_nine164 {x:ℕ}(h:x%3=2):∃ i:Fin 3,(x:ZMod 9)=rNine164 i:=by
  let i:Fin 3:=⟨(x%9)/3,by omega⟩
  refine ⟨i,?_⟩
  unfold rNine164
  apply cast_nine164
  dsimp[i]
  omega

private theorem repr_u_nine164 {x:ℕ}(h:x%3=1):∃ i:Fin 3,(x:ZMod 9)=uNine164 i:=by
  let i:Fin 3:=⟨(x%9)/3,by omega⟩
  refine ⟨i,?_⟩
  unfold uNine164
  apply cast_nine164
  dsimp[i]
  omega

private theorem phi_carrier_nine164 {r p q m B:ℕ}(hR:1 ≤ r)(hPhi:9∣m.totient)
    (hBM:B*(p*q)=carrier152 r)
    (hP:(r-1)*(p*q)*m=beta154 r p q*m.totient+B):
    ((r:ZMod 9)-1)*((p:ZMod 9)*q)^2*m=(r:ZMod 9)^2*((r:ZMod 9)-1)+6*r+6:=by
  let W:=p*q
  have E:(r-1)*W^2*m=carrier152 r+W*beta154 r p q*m.totient:=by
    change B*W=carrier152 r at hBM
    change (r-1)*W*m=beta154 r p q*m.totient+B at hP
    have I:=congrArg (fun x:ℕ=>W*x) hP
    nlinarith only[I,hBM]
  have I:=congrArg (fun x:ℕ=>(x:ZMod 9)) E
  unfold carrier152 at I
  push_cast [Nat.cast_sub hR] at I
  rw[(ZMod.natCast_eq_zero_iff _ 9).mpr hPhi,mul_zero,add_zero] at I
  dsimp[W] at I
  push_cast at I
  exact I

private theorem r_nine164 {r p q m B:ℕ}(hR:1 ≤ r)
    (hr:r%3=2)(hp:p%3=2)(hq:q%3=2)(hm3:m%3=1)
    (hEven:Even m.primeFactors.card)(hPhi:9∣m.totient)
    (hm:m ≠ 0)(he:∀ t ∈ m.primeFactors,m.factorization t=1)
    (hT:∀ t ∈ m.primeFactors,t%3=1)
    (hBM:B*(p*q)=carrier152 r)
    (hP:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hS:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r):
    r%9=2^(m.primeFactors.card+1)%9:=by
  let k:=m.primeFactors.card
  have U:2^k%3=1:=by rw[two_pow_three164,if_pos hEven]
  have hM:=squarefree_sigma_nine164 hm he hT
  have hP9:=phi_carrier_nine164 hR hPhi hBM hP
  have hS9:=congrArg (fun x:ℕ=>(x:ZMod 9)) hS
  unfold gamma154 sigmaCarrier154 at hS9
  push_cast at hS9
  let γ:ZMod 9:=(r:ZMod 9)^2*(((p:ZMod 9)^2+p+1)*((q:ZMod 9)^2+q+1))
  let C:ZMod 9:=(r:ZMod 9)^4+(r:ZMod 9)^3+3*(r:ZMod 9)^2+6*r+6
  let D:ZMod 9:=(r:ZMod 9)^2+r+1
  let W:ZMod 9:=(p:ZMod 9)*q
  change γ*(σ 1 m:ℕ)=D*W^2*m+C at hS9
  have hCombined:γ*2^k*((m:ZMod 9)+1)=2*(D*W^2*m+C):=by
    calc
      _=γ*(2^k*((m:ZMod 9)+1)):=by ring
      _=γ*(2*(σ 1 m:ℕ)):=by rw[←hM]
      _=2*(γ*(σ 1 m:ℕ)):=by ring
      _=_:=by rw[hS9]
  obtain ⟨i,I⟩:=repr_r_nine164 hr
  obtain ⟨j,J⟩:=repr_r_nine164 hp
  obtain ⟨l,L⟩:=repr_r_nine164 hq
  obtain ⟨u,M⟩:=repr_u_nine164 hm3
  obtain ⟨z,Z⟩:=repr_u_nine164 U
  have Z':(2:ZMod 9)^k=uNine164 z:=by exact_mod_cast Z
  dsimp[γ,C,D,W] at hCombined
  rw[I,J,L,M,Z'] at hCombined
  rw[I,J,L,M] at hP9
  have E:=table_nine164 i j l u z hP9 (by simpa only[mul_assoc] using hCombined)
  have G:(r:ZMod 9)=2*(2:ZMod 9)^k:=by rw[I,Z'];exact E
  apply (ZMod.natCast_eq_natCast_iff' _ _ 9).mp
  push_cast
  rw[pow_succ',←G]

end Pair78

namespace Pair78

private theorem upper_nine164 {u r s p q m:ℕ}(hr:r.Prime)(hs:s.Prime)(hrs:r≠s)
    (hp:p.Prime)(hq:q.Prime)(hpq:p≠q)
    (hcp:p.Coprime m)(hcq:q.Coprime m)
    (hU:u=p^2*q^2*m)(hAB:u+6=r^2*s)(hPhi:(u+6).totient=u.totient+12)
    (hr3:r%3=2)(hmPhi:9∣m.totient):
    s%9=7:=by
  have pqcp:Nat.Coprime (p^2) (q^2):=(((Nat.coprime_primes hp hq).mpr hpq).pow_left _).pow_right _
  have cm:Nat.Coprime (p^2*q^2) m:=Nat.Coprime.mul_left (hcp.pow_left _) (hcq.pow_left _)
  have D:9∣u.totient:=by
    rw[hU,Nat.totient_mul cm]
    exact dvd_mul_of_dvd_right hmPhi _
  have E:u.totient+12=r*(r-1)*(s-1):=by
    rw[←hPhi,hAB,Nat.totient_mul (((Nat.coprime_primes hr hs).mpr hrs).pow_left _),
       Nat.totient_prime_pow hr (by decide:0 < 2),Nat.totient_prime hs,pow_one]
  have F:=congrArg (fun x:ℕ=>(x:ZMod 9)) E
  push_cast [Nat.cast_sub hr.one_le,Nat.cast_sub hs.one_le] at F
  rw[(ZMod.natCast_eq_zero_iff _ 9).mpr D,zero_add] at F
  have H: (r:ZMod 9)*((r:ZMod 9)-1)=2:=by
    have I:r%9=2 ∨ r%9=5 ∨ r%9=8:=by omega
    rw[←ZMod.natCast_mod r 9]
    rcases I with J|J|J <;> rw[J] <;> decide
  rw[H] at F
  have I:(s:ZMod 9)=7:=by
    have J:=congrArg (fun x:ZMod 9=>5*x) F
    have K:(5:ZMod 9)*12=6:=by decide
    rw[K,←mul_assoc,show (5:ZMod 9)*2=1 by decide,one_mul] at J
    calc
      (s:ZMod 9)=((s:ZMod 9)-1)+1:=by ring
      _=6+1:=by rw[←J]
      _=7:=by decide
  exact (ZMod.natCast_eq_natCast_iff' s 7 9).mp I

private def TernaryExtra164 (r s p q m:ℕ):Prop :=
  r%3=2 ∧ p%3=2 ∧ q%3=2 ∧
  (∀ t ∈ m.primeFactors,t%3=1) ∧ m%3=1 ∧
  Even m.primeFactors.card ∧ 4 ≤ m.primeFactors.card ∧
  3^m.primeFactors.card∣m.totient ∧
  r%9=2^(m.primeFactors.card+1)%9 ∧ s%9=7

theorem ternary_extra164 {u r s p q m B:ℕ}(hr:r.Prime)(hs:s.Prime)(hrs:r ≠ s)
    (hp:p.Prime)(hq:q.Prime)(hR:4096 ≤ r)(hrp:r < p)(hpq:p < q)
    (hm:m ≠ 0)(he:∀ t ∈ m.primeFactors,m.factorization t=1)
    (hcp:p.Coprime m)(hcq:q.Coprime m)(hk:3 ≤ m.primeFactors.card)
    (hSep:∀ t ∈ m.primeFactors,7*r < t)
    (hU:u=p^2*q^2*m)(hAB:u+6=r^2*s)(hPhi:(u+6).totient=u.totient+12)
    (hBM:B*(p*q)=carrier152 r)
    (hP:(r-1)*(p*q)*m=beta154 r p q*m.totient+B)
    (hS:gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r):
    TernaryExtra164 r s p q m:=by
  obtain ⟨hPr,hQr,hT,hNon⟩:=cofactor_three_residues164 (B:=B) hr hp hq hR hrp hpq hm he hSep hS
  obtain ⟨hM3,hSig3,hPhi3⟩:=cofactor_mod_three164 hm he hT
  have hPhi9:9∣m.totient:=by
    have I:(3:ℕ)^2∣3^m.primeFactors.card:=pow_dvd_pow 3 (by omega)
    exact I.trans hPhi3
  have hR3:=r_three164 hr.one_le (prime_three164 hr (by omega)) hPr hQr hM3 hPhi9 hBM hP
  have hEven:=even_support164 hR3 hPr hQr hM3 hSig3 hS
  have hR9:=r_nine164 hr.one_le hR3 hPr hQr hM3 hEven hPhi9 hm he hT hBM hP hS
  have hS9:=upper_nine164 hr hs hrs hp hq hpq.ne hcp hcq hU hAB hPhi hR3 hPhi9
  have h4:4 ≤ m.primeFactors.card:=by obtain ⟨j,hj⟩:=hEven;omega
  exact ⟨hR3,hPr,hQr,hT,hM3,hEven,h4,hPhi3,hR9,hS9⟩

end Pair78

namespace Pair78

/-- The actual cofactor count now controls the power in the upper
prime estimate, not merely the fixed lower threshold r^6. -/
theorem cofactor_support_mass164 {u r s p q m:ℕ}(hr:0 < r)
    (hrp:r < p)(hpq:p < q)(hm:m ≠ 0)
    (he:∀ t ∈ m.primeFactors,m.factorization t=1)
    (hSep:∀ t ∈ m.primeFactors,7*r < t)
    (hU:u=p^2*q^2*m)(hAB:u+6=r^2*s):
    (7*r)^m.primeFactors.card ≤ m ∧
    7^m.primeFactors.card*r^(m.primeFactors.card+2) < s:=by
  let k:=m.primeFactors.card
  have H0:(7*r)^k ≤ ∏ t ∈ m.primeFactors,t:=
    Finset.pow_card_le_prod _ _ _ (fun t ht=>(hSep t ht).le)
  rw[product156 hm he] at H0
  have Hm:7^k*r^k ≤ m:=by rw[←mul_pow];exact H0
  have Hp:r^2 ≤ p^2:=Nat.pow_le_pow_left hrp.le _
  have Hq:r^2 ≤ q^2:=Nat.pow_le_pow_left (by omega) _
  have HW:r^2*r^2 ≤ p^2*q^2:=Nat.mul_le_mul Hp Hq
  have H:=Nat.mul_le_mul HW Hm
  have H':r^2*(7^k*r^(k+2)) ≤ u:=by
    rw[hU,pow_add]
    nlinarith only[H]
  have J:r^2*(7^k*r^(k+2)) < r^2*s:=by omega
  exact ⟨H0,(Nat.mul_lt_mul_left (by positivity)).mp J⟩

/-- Retain the actual cofactor count in the defect error. Its
normalized error is at most r^(-k-4). -/
theorem support_defect164 {u r s k:ℕ}(hr:r.Prime)(hs:s.Prime)(hrs:r≠s)
    (hR:4096 ≤ r)(hk:1 ≤ k)(hS:7^k*r^(k+2) < s)
    (hAB:u+6=r^2*s)(hPhi:(u+6).totient=u.totient+12)(hSig:σ 1 (u+6)=σ 1 u+4):
    r^(k+4)*(u^2-u.totient*σ 1 u) ≤ (r^(k+1)+1)*u^2:=by
  have hK:7 ≤ 7^k:=by simpa using Nat.pow_le_pow_right (by decide:0 < 7) hk
  have hS7:7*r^(k+2) < s:=(Nat.mul_le_mul_right _ hK).trans_lt hS
  have hRpow:r^2 ≤ r^(k+2):=Nat.pow_le_pow_right hr.pos (by omega)
  have hS4:4*r^2 ≤ s:=by
    have I:=Nat.mul_le_mul_left 4 hRpow
    omega
  have hExtra:=defect_extra_bound158 hR hS4
  have hId:=(defect_exact156 hr hs hrs hAB hPhi hSig).2
  let D:=u^2-u.totient*σ 1 u
  change r^3*D+36=u^2+defectExtra156 r s at hId
  have hUs:120 ≤ r^2*s:=by
    have I:=Nat.mul_le_mul_right r hR
    have J:=Nat.mul_le_mul_left (r^2) hs.one_le
    nlinarith only[I,J,hR]
  have hU:19*r^2*s ≤ 20*u:=by nlinarith only[hUs,hAB]
  have hU2:=Nat.pow_le_pow_left hU 2
  have hSscaled:7*r^(k+6)*s < (r^2*s)^2:=by
    calc
      _=7*r^(k+2)*(r^4*s):=by
        rw[show k+6=k+2+4 by omega,pow_add]
        ring
      _<s*(r^4*s):=Nat.mul_lt_mul_of_pos_right hS7 (Nat.mul_pos (pow_pos hr.pos _) hs.pos)
      _=(r^2*s)^2:=by ring
  have hMass:5*r^(k+6)*s ≤ u^2:=by nlinarith only[hSscaled,hU2]
  have hB:r^(k+1)*defectExtra156 r s ≤ 5*r^(k+6)*s:=by
    calc
      _≤r^(k+1)*(5*r^5*s):=Nat.mul_le_mul_left _ hExtra
      _=_:=by rw[show k+6=k+1+5 by omega,pow_add];ring
  have hI:r^(k+4)*D+36*r^(k+1)=r^(k+1)*u^2+r^(k+1)*defectExtra156 r s:=by
    have I:=congrArg (fun x:ℕ=>r^(k+1)*x) hId
    rw[show k+4=k+1+3 by omega,pow_add]
    nlinarith only[I]
  change r^(k+4)*D ≤ (r^(k+1)+1)*u^2
  nlinarith only[hMass,hB,hI,Nat.zero_le (36*r^(k+1))]

end Pair78

namespace Pair78

private theorem scale_support164 {r p q U A D k Z T:ℤ}
    (hr:11 ≤ r)(hp:2 ≤ p)(hq:2 ≤ q)(hU:0 < U)
    (hk:0 ≤ k)(hA:U ≤ r*A)(hE:r*(p+q-1) ≤ p*q)
    (hZ:0 ≤ Z)(hCap:r^2*Z*D≤T*U^2)
    (hI:p*q*(p*q*A-(p+q-1)*U)^2≤
      k*((p*q)^3*D-(p^3+q^3-1)*U^2)):
    (p*q-r*(p+q-1))^2*(p*q)*Z+k*(p^3+q^3-1)*r^2*Z≤k*T*(p*q)^3:=by
  let E:=p*q-r*(p+q-1)
  let X:=p*q*A-(p+q-1)*U
  have hR:0 ≤ E*U:=mul_nonneg (sub_nonneg.mpr hE) hU.le
  have hX:E*U ≤ r*X:=by
    dsimp[E,X]
    nlinarith only[mul_le_mul_of_nonneg_left hA (show 0 ≤ p*q by positivity)]
  have hX2:(E*U)^2 ≤ (r*X)^2:=by
    nlinarith only[mul_nonneg (show 0 ≤ r*X-E*U by omega) (show 0 ≤ r*X+E*U by omega)]
  change p*q*X^2 ≤ _ at hI
  have hS1:=mul_le_mul_of_nonneg_right hX2 (show 0 ≤ p*q by positivity)
  have hS2:=mul_le_mul_of_nonneg_right hI (sq_nonneg r)
  have hS3:E^2*(p*q)*U^2 ≤ k*r^2*((p*q)^3*D-(p^3+q^3-1)*U^2):=by
    nlinarith only[hS1,hS2]
  have hS4:=mul_le_mul_of_nonneg_right hS3 hZ
  have hS5:=mul_le_mul_of_nonneg_left hCap (show 0 ≤ k*(p*q)^3 by positivity)
  have hS6:(E^2*(p*q)*Z+k*(p^3+q^3-1)*r^2*Z)*U^2 ≤
      (k*T*(p*q)^3)*U^2:=by nlinarith only[hS4,hS5]
  exact le_of_mul_le_mul_right hS6 (sq_pos_of_pos hU)

/-- The upper repeated-prime gap retains the full support-dependent
exponent. In particular for k=4 the additive error coefficient
falls from three to one, and for k≥6 it decays faster still. -/
theorem two_square_gap164 {u r s p q m:ℕ}(hu0:u ≠ 0)
    (hr:r.Prime)(hs:s.Prime)(hrs:r≠s)(hR:4096 ≤ r)
    (hab:u+6=r^2*s)(hphi:(u+6).totient=u.totient+12)(hsig:σ 1 (u+6)=σ 1 u+4)
    (hp:p.Prime)(hq:q.Prime)(hm:m ≠ 0)(hpq:p≠q)
    (hcp:p.Coprime m)(hcq:q.Coprime m)(hU:u=p^2*q^2*m)
    (he:∀ t ∈ m.primeFactors,m.factorization t=1)
    (hGapP:r*(p+q-1) ≤ p*q)(hk:1 ≤ m.primeFactors.card)
    (hS:7^m.primeFactors.card*r^(m.primeFactors.card+2) < s):
    let k:=m.primeFactors.card
    (p*q-r*(p+q-1))^2*(p*q)*r^(k+2)+k*(p^3+q^3-1)*r^(k+4)≤
      k*(r^(k+1)+1)*(p*q)^3:=by
  let k:=m.primeFactors.card
  have hrZ:11 ≤ (r:ℤ):=by exact_mod_cast (show 11 ≤ r by omega)
  have hUZ:(u:ℤ)+6=(r:ℤ)^2*s:=by exact_mod_cast hab
  have hPhiN:u.totient+12=r*(r-1)*(s-1):=by
    rw[←hphi,hab,Nat.totient_mul (((Nat.coprime_primes hr hs).mpr hrs).pow_left _),
       Nat.totient_prime_pow hr (by decide:0 < 2),Nat.totient_prime hs,pow_one]
  have hPhi:(u.totient:ℤ)+12=(r:ℤ)*((r:ℤ)-1)*((s:ℤ)-1):=by
    zify[hr.one_le,hs.one_le] at hPhiN
    exact hPhiN
  have hLe:u.totient*σ 1 u≤u^2 := (defect_exact156 hr hs hrs hab hphi hsig).1
  have hCap:=support_defect164 hr hs hrs hR hk hS hab hphi hsig
  zify[hLe] at hCap
  change (r:ℤ)^(k+4)*((u:ℤ)^2-(u.totient:ℤ)*(σ 1 u:ℤ))≤((r:ℤ)^(k+1)+1)*(u:ℤ)^2 at hCap
  rw[show k+4=2+(k+2) by omega,pow_add] at hCap
  have hA:(u:ℤ)≤(r:ℤ)*((u:ℤ)-(u.totient:ℤ)):=by
    have E1:(u:ℤ)=(r:ℤ)^2*s-6:=by omega
    have E2:(u.totient:ℤ)=(r:ℤ)*((r:ℤ)-1)*((s:ℤ)-1)-12:=by omega
    rw[E1,E2]
    nlinarith only[hrZ,mul_nonneg (sq_nonneg (r:ℤ)) (show 0 ≤ (r:ℤ)-1 by omega)]
  have hI:=two_square_split144 hp hq hm hpq hcp hcq hU he
  dsimp at hI
  have hpZ:2 ≤ (p:ℤ):=by exact_mod_cast hp.two_le
  have hqZ:2 ≤ (q:ℤ):=by exact_mod_cast hq.two_le
  have huZ:0 < (u:ℤ):=by exact_mod_cast Nat.pos_of_ne_zero hu0
  have hP1:1 ≤ p+q:=by have J:=hp.two_le;omega
  have hE_Z:(r:ℤ)*((p:ℤ)+q-1)≤(p:ℤ)*q:=by
    zify[hP1] at hGapP
    exact hGapP
  have hBound:=scale_support164 hrZ hpZ hqZ huZ (Int.natCast_nonneg _) hA hE_Z
    (show 0≤(r:ℤ)^(k+2) by positivity) hCap hI
  have hP3:1 ≤ p^3+q^3:=by have H:0 < p^3:=pow_pos hp.pos _;omega
  dsimp only
  zify[hP1,hP3,hGapP]
  change ((p:ℤ)*q-(r:ℤ)*((p:ℤ)+q-1))^2*((p:ℤ)*q)*(r:ℤ)^(k+2)+
    (k:ℤ)*((p:ℤ)^3+(q:ℤ)^3-1)*(r:ℤ)^(k+4)≤(k:ℤ)*((r:ℤ)^(k+1)+1)*((p:ℤ)*q)^3
  rw[show (r:ℤ)^(k+4)=(r:ℤ)^2*(r:ℤ)^(k+2) by rw[show k+4=2+(k+2) by omega,pow_add (r:ℤ) 2 (k+2)]]
  simpa only[mul_assoc] using hBound

end Pair78

namespace Pair78

private theorem carrier_even164 {r p q B:ℕ}(hr:Odd r)(hp:Odd p)(hq:Odd q)
    (hBM:B*(p*q)=carrier152 r):Even B:=by
  have hR:2∣r-1:=by have J:=Nat.odd_iff.mp hr;omega
  have hA:2∣carrier152 r:=by
    unfold carrier152
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hR _) (by omega)) (by decide)
  rw[←hBM] at hA
  have hW:¬2∣p*q:=by have J:=Nat.odd_iff.mp (hp.mul hq);omega
  have hB:2∣B:=(Nat.prime_two.dvd_mul.mp hA).resolve_right hW
  exact Nat.even_iff.mpr (Nat.mod_eq_zero_of_dvd hB)

/-- For at least eight simple factors the small error in the
support-sensitive estimate is below one after clearing the
common integer scale. -/
theorem support_scale_small164 {r W k:ℕ}(hR:4096 ≤ r)(hW:2*W<r^3)(hk:8 ≤ k):
    k*W^3 < r^(k+1):=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le hk
  induction j with
  |zero=>
    have H:=Nat.pow_lt_pow_left hW (by decide:3≠0)
    change 8*W^3<r^(8+1)
    rw[show 8+1=3*3 by decide,pow_mul]
    nlinarith only[H]
  |succ j ih=>
    have H:=Nat.mul_le_mul_right (W^3) (show 8+(j+1) ≤ 2*(8+j) by omega)
    have I:=Nat.mul_lt_mul_of_pos_left (ih (by omega)) (by decide:0 < 2)
    have J:=Nat.mul_le_mul_right (r^(8+j+1)) (show 2≤r by omega)
    calc
      (8+(j+1))*W^3 ≤ (2*(8+j))*W^3:=H
      _=2*((8+j)*W^3):=by ring
      _<2*r^(8+j+1):=I
      _≤r*r^(8+j+1):=J
      _=r^(8+(j+1)+1):=by
        rw[show 8+(j+1)+1=(8+j+1)+1 by omega]
        exact (pow_succ' r (8+j+1)).symm

/-- Integrality removes the remaining error completely whenever the
cofactor scale exceeds kW^3. -/
theorem integer_gap164 {r W E S k:ℕ}(hSmall:k*W^3 < r^(k+1))
    (hGap:E^2*W*r^(k+2)+k*S*r^(k+4)≤k*(r^(k+1)+1)*W^3):
    E^2*W*r+k*S*r^3≤k*W^3:=by
  let A:=E^2*W*r+k*S*r^3
  let C:=k*W^3
  let Z:=r^(k+1)
  have I:Z*A≤Z*C+C:=by
    rw[show r^(k+2)=r^(k+1)*r by rw[show k+2=k+1+1 by omega,pow_succ],
      show r^(k+4)=r^(k+1)*r^3 by rw[show k+4=k+1+3 by omega,pow_add]] at hGap
    change r^(k+1)*A≤r^(k+1)*C+C
    dsimp[A,C]
    nlinarith only[hGap]
  change A≤C
  by_contra! h
  have J:=Nat.mul_le_mul_left Z (show C+1≤A by omega)
  change C<Z at hSmall
  nlinarith only[I,J,hSmall]

theorem high_support_integer164 {u r s p q m B:ℕ}
    (hR:4096 ≤ r)(hr:Odd r)(hp:Odd p)(hq:Odd q)(hB:0 < B)
    (hBM:B*(p*q)=carrier152 r)
    (hGap:(p*q-r*(p+q-1))^2*(p*q)*r^(m.primeFactors.card+2)+
      m.primeFactors.card*(p^3+q^3-1)*r^(m.primeFactors.card+4)≤
      m.primeFactors.card*(r^(m.primeFactors.card+1)+1)*(p*q)^3):
    let k:=m.primeFactors.card
    (k*(p*q)^3 < r^(k+1)→(p*q-r*(p+q-1))^2*(p*q)*r+k*(p^3+q^3-1)*r^3≤k*(p*q)^3) ∧
    (8 ≤ k→(p*q-r*(p+q-1))^2*(p*q)*r+k*(p^3+q^3-1)*r^3≤k*(p*q)^3):=by
  dsimp only
  constructor
  · intro h
    exact integer_gap164 h hGap
  · intro hk
    have hEven:=carrier_even164 hr hp hq hBM
    have h2:2 ≤ B:=by obtain ⟨j,hj⟩:=hEven;omega
    have hW:2*(p*q)<r^3:=by
      have I:=Nat.mul_le_mul_right (p*q) h2
      exact (I.trans_eq hBM).trans_lt (carrier_bound158 hR).2
    exact integer_gap164 (support_scale_small164 hR hW hk) hGap

end Pair78

namespace Pair78

private def NewExtra160 (r p q m B:ℕ):Prop :=
    let W:ℤ:=(p:ℤ)*q
    let E:ℤ:=W-(r:ℤ)*((p:ℤ)+q-1)
    let R:ℤ:=((p:ℤ)^3-1)*((q:ℤ)^3-1)
    let S:ℤ:=(p:ℤ)^3+(q:ℤ)^3-1
    let k:=m.primeFactors.card
    let l:=k+min (threeClass160 m) (oneClass160 m+1)
    0  <  symL160 r W E ∧
    symL160 r W E*m+(beta154 r p q:ℤ)*sigmaCarrier154 r-(gamma154 r p q:ℤ)*B=
      (beta154 r p q:ℤ)*gamma154 r p q*((m.totient:ℤ)+(σ 1 m:ℤ)-2*m) ∧
    (beta154 r p q:ℤ)^2*(W^3-(r:ℤ)^3*S)  <  (r:ℤ)^3*R*(E+1)^2 ∧
    2*(r:ℤ)^2*((p:ℤ)+q) < (E+1)^2 ∧
    2^(k+oneClass160 m)∣m.totient ∧ 2^(k+threeClass160 m)∣σ 1 m ∧
    oneClass160 m+threeClass160 m=k ∧
    2^l∣dyadicCarrier158 r ∧ r%2^l=oddRoot160 (l-1) ∧
    l < 4*Nat.clog 2 r+2 ∧
    2*r < q ∧ r < (q-2*r)^2 ∧ 2*(B:ℤ) < ((p:ℤ)-r-B)^2 ∧ m%8=5 ∧ Even (threeClass160 m) ∧
    (0 < oneClass160 m → 0 < threeClass160 m → 2^(k+2)∣dyadicCarrier158 r)

private def BroadWitness158 (u r p q m:ℕ):Prop :=
  p.Prime ∧ q.Prime ∧ r     <     p ∧ p     <     q ∧ m ≠ 0 ∧ p.Coprime m ∧ q.Coprime m ∧
  u=p^2*q^2*m ∧ (∀ t ∈ m.primeFactors,m.factorization t=1)

/-- The entire ordered two-square shape with r ≥ 4096, with no assumed
near-gap, carrier, moment, support-count or defect restriction. -/
private def BroadSector158 (u r j d:ℕ):Prop :=
  j=1 ∧ d=1 ∧ 4096 ≤ r ∧ ∃ p q m:ℕ,BroadWitness158 u r p q m

private def BroadRefined164 (u r s j d:ℕ):Prop :=
  j=1 ∧ d=1 ∧ 4096 ≤ r ∧ ∃ p q m B:ℕ,
    BroadWitness158 u r p q m ∧
    0    <    B ∧ 4*B    <    r ∧ B    <    p-r ∧ B*(p*q)=carrier152 r ∧ r*(p+q-1)    <    p*q ∧
    p ∣ (p-r)^3+(p-r)^2+6*(p-r)-6 ∧
    (let a:=((p:ℤ)-2*r).natAbs; 15 ≤ a ∧ p ≤ a^3+2*a^2+24*a+48) ∧
    2^m.primeFactors.card ∣ dyadicCarrier158 r ∧ m.primeFactors.card    <    4*Nat.clog 2 r+2 ∧
    7*p    <    16*r ∧ (p-2*r)^2 ≤ 6*m.primeFactors.card*r ∧
    (r-1)*(p*q)*m=beta154 r p q*m.totient+B ∧
    gamma154 r p q*σ 1 m=(r^2+r+1)*(p*q)^2*m+sigmaCarrier154 r ∧
    Nat.Coprime (p*q) (beta154 r p q*m.totient) ∧
    Nat.Coprime ((p*q)^2) (gamma154 r p q*σ 1 m) ∧
    (m ≡ ((5*r^2+1) / 6)*((2*r-1)*B^2) [MOD r^2]) ∧
    (∀ x:ℕ,alpha154 p q*x+12≡0 [MOD r]→ beta154 r p q*x+B≡0 [MOD p*q]→
      x≡m.totient [MOD r*(p*q)]) ∧
    (∀ x:ℕ,gamma154 r p q*x≡sigmaCarrier154 r [MOD (p*q)^2]→x≡σ 1 m [MOD (p*q)^2]) ∧
    (∀ l:ℕ,l ∣ B→l ∣ sigmaCarrier154 r→l ∣ 29) ∧
    (r^2*s≡6 [MOD (p*q)^2]) ∧
    (∀ x:ℕ,r^2*x≡6 [MOD (p*q)^2]→x≡s [MOD (p*q)^2]) ∧
    Extra156 u r s p q m B ∧
    u.gcd u.totient=p*q ∧ u.gcd (σ 1 u)=m.gcd (sigmaCarrier154 r) ∧
    (∀ t ∈ m.primeFactors,p    <    t) ∧
    ((p-r)*q    <    2*r*(p-1) → ∀ t ∈ m.primeFactors,q    <    t) ∧ NewExtra160 r p q m B ∧ ExactExtra162 r p q m ∧ TernaryExtra164 r s p q m ∧
    (7*r)^m.primeFactors.card ≤ m ∧ 7^m.primeFactors.card*r^(m.primeFactors.card+2) < s ∧
    r^(m.primeFactors.card+4)*(u^2-u.totient*σ 1 u) ≤ (r^(m.primeFactors.card+1)+1)*u^2 ∧
    (let k:=m.primeFactors.card;
      (p*q-r*(p+q-1))^2*(p*q)*r^(k+2)+k*(p^3+q^3-1)*r^(k+4)≤k*(r^(k+1)+1)*(p*q)^3) ∧
    (let k:=m.primeFactors.card;
      (k*(p*q)^3 < r^(k+1)→(p*q-r*(p+q-1))^2*(p*q)*r+k*(p^3+q^3-1)*r^3≤k*(p*q)^3) ∧
      (8 ≤ k→(p*q-r*(p+q-1))^2*(p*q)*r+k*(p^3+q^3-1)*r^3≤k*(p*q)^3))

/-- All conclusions of the strict cofactor / defect analysis now hold
throughout the broad ordered two-square sector, without the previous
near-gap witness. -/
theorem refine_broad164 {u r s j d:ℕ} (hu:Odd u) (hr:r.Prime) (hs:s.Prime) (hrs:r ≠ s)
    (hr4:r%4=3) (hs8:s%8=3)
    (hab:u+6=r^(2*j)*s^d) (hphi:(u+6).totient=u.totient+12)
    (hsig:σ 1 (u+6)=σ 1 u+4) (hc:3 ≤ (u.primeFactors.filter fun t=>Odd (u.factorization t)).card)
    (h:BroadSector158 u r j d):BroadRefined164 u r s j d := by
  obtain ⟨hj,hd,hR,p,q,m,hW⟩:=h
  have hCopy:=hW
  obtain ⟨hp,hq,hrp,hpq,hm,hcp,hcq,hU,hE⟩:=hW
  have hAB:u+6=r^2*s:=by simpa[hj,hd] using hab
  have hCard:=cofactor_card156 hp.pos hq.pos hm hU hc
  have hm8:=cofactor_size158 hm hE hCard
  have hOddR:Odd r:=Nat.odd_iff.mpr (by omega)
  have hOddP:Odd p:=by
    apply hu.of_dvd_nat
    rw[hU,pow_two]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have hOddQ:Odd q:=by
    apply hu.of_dvd_nat
    rw[hU]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by decide:2 ≠ 0)) (p^2)) m
  have hOddM:Odd m:=hu.of_dvd_nat (by rw[hU];exact dvd_mul_left _ _)
  obtain ⟨B,hB,hBr,hBM,hE1,hP,hS⟩:=
    broad_carrier158 hr hs hrs hR hp hq hrp hpq (by omega:1    <    m) hcp hcq hU hAB hphi hsig
  have hE0:=hE1.le
  have hDy:=dyadic_cap158 hOddR hOddP hOddQ hr.one_le hm hOddM hE hBM hP hS
  have hK:=dyadic_log158 hR hDy
  have hS0:=bootstrap_upper158 hR hrp hpq hU hAB hm8
  have hRet0:=two_square_gap158 hu.pos.ne' hr hs hrs hR hS0 hAB hphi hsig hp hq hm hpq.ne hcp hcq hU hE hE0
  dsimp only at hRet0
  have hDef:(p*q-r*(p+q-1))^2*(p*q)*r^2 ≤ m.primeFactors.card*(r+2)*(p*q)^3:=by omega
  obtain ⟨hCP,hCS⟩:=repeated_coprime154 hR hp hq hrp hpq hB hBr hBM hP hS
  have hEdges2:∀ t ∈ m.primeFactors,B    <    t→t.Coprime (beta154 r p q) ∧ t.Coprime m.totient:=
    (support_edges154 hm hE hB hP hS hCP hCS).2.1
  have hBW:B    <    p*q:=by
    have H:p ≤ p*q:=by simpa using Nat.mul_le_mul_left p hq.one_le
    omega
  have hBounds (t:ℕ)(ht:t ∈ m.primeFactors):=
    cofactor_prime_bound158 hR hp.pos hq.pos hBW hm hE hE0 hP hDef ht
  have hSimple (t:ℕ)(ht:t ∈ m.primeFactors):
      r^2*(r-2)^2    <    m.primeFactors.card*(r+2)*t^2:=(hBounds t ht).2.2
  have hSep (t:ℕ)(ht:t ∈ m.primeFactors):7*r    <    t:=
    cofactor_sep158 hR (support64_152 hr hR hK) (hSimple t ht)
  have hMass:=cofactor_mass158 hR hm hE hCard hSep hSimple
  have hC:=sigmaCarrier_bound156 hR
  obtain ⟨hSbound,hSbig⟩:=cofactor_upper_prime156 hR hrp hpq hU hAB hMass
  have hDefNew:=sharp_defect156 hr hs hrs hR hSbig hAB hphi hsig
  have hRet:=two_square_gap156 hu.pos.ne' hr hs hrs hR hSbig hAB hphi hsig hp hq hm hpq.ne hcp hcq hU hE hE0
  have hDefOld:(p*q-r*(p+q-1))^2*(p*q)*r^3 ≤ m.primeFactors.card*(r^2+64)*(p*q)^3:=by
    dsimp only at hRet
    have H:(p*q-r*(p+q-1))^2*(p*q)*r^6 ≤ m.primeFactors.card*(r^5+3)*(p*q)^3:=by omega
    have hPoly:r^5+3 ≤ (r^2+64)*r^3:=by
      have I:0    <    r^3:=pow_pos hr.pos _
      nlinarith only[I]
    have I:=Nat.mul_le_mul_left (m.primeFactors.card*(p*q)^3) hPoly
    have J:r^3*((p*q-r*(p+q-1))^2*(p*q)*r^3) ≤ 
      r^3*(m.primeFactors.card*(r^2+64)*(p*q)^3):=by nlinarith only[H,I]
    exact Nat.le_of_mul_le_mul_left J (pow_pos hr.pos _)
  have hSharp:=sharp_p152 hR hp.pos hpq.le hE0 (support64_152 hr hR hK) hDefOld
  have hAsym:=asymptotic_p154 hR hp.pos hpq.le hE0 hSharp hDefOld
  have hLo:r*(p-1)    <    (p-r)*q:=by
    zify[show 1 ≤ p+q by omega,hp.one_le,hrp.le] at hE1 ⊢
    nlinarith only[hE1]
  have hL:r*p*(p-1)*B     <     (p-r)*carrier152 r:=by
    have H:=Nat.mul_lt_mul_of_pos_right hLo (Nat.mul_pos hp.pos hB)
    rw[←hBM]
    nlinarith only[H]
  have hQuarter:=carrier_quarter152 hR hrp hL
  have hBd:B   <   p-r:=by
    by_contra! h
    have H:=Nat.mul_le_mul_right (carrier152 r) h
    have J:=Nat.mul_lt_mul_of_pos_left (carrier_bound158 hR).2 hB
    have hP1:r ≤ p-1:=by omega
    have hPP:=Nat.mul_le_mul hrp.le hP1
    have K:=Nat.mul_le_mul_left (r*B) hPP
    nlinarith only[H,J,K,hL]
  have hGapD:=gap_divisor152 hR hrp hBM
  have hSigned:=signed_gap_bound154 hR hrp hBM
  have hSlope (t:ℕ)(ht:t ∈ m.primeFactors):
      B    <    m / t ∧ beta154 r p q    <    (p*q-r*(p+q-1))*t ∧
      r^6*(r-1)^2*(p*q)^3+m.primeFactors.card*(p^3+q^3-1)*r^8*t^2     <    
        m.primeFactors.card*(r^5+3)*(p*q)^3*t^2:=by
    have hV:=cofactor_quotient156 hR hm hE hBr hCard hSep ht
    have hT:B    <    t:=by have J:=hSep t ht;omega
    have hCp:=(hEdges2 t ht hT).1
    have hStrict:=cofactor_strict_slope156 hV (Nat.prime_of_mem_primeFactors ht) hCp (hBounds t ht).1
    exact ⟨hV,hStrict,joint_prime_bound156 hR hp.pos hq.pos hE0 hStrict hRet⟩
  have hEx:=sigma_exception156 hR hSep
  have hCprime (t:ℕ)(ht:t ∈ m.primeFactors):t.Coprime (beta154 r p q*m.totient):=by
    have hT:B    <    t:=by have J:=hSep t ht;omega
    obtain ⟨h1,h2⟩:=hEdges2 t ht hT
    exact h1.mul_right h2
  have hCm:m.Coprime (beta154 r p q*m.totient):=by
    have J:Nat.Coprime (∏ t ∈ m.primeFactors,t) (beta154 r p q*m.totient):=
      Nat.Coprime.prod_left (fun t ht=>hCprime t ht)
    simpa only[product156 hm hE] using J
  have hDiv (a:ℕ)(ha:a ∣ m):a ∣ gamma154 r p q*σ 1 m ↔ a ∣ sigmaCarrier154 r:=
    sigma_divisor154 hS (dvd_mul_of_dvd_right ha _)
  have hG:m.gcd (gamma154 r p q*σ 1 m)=m.gcd (sigmaCarrier154 r):=by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((hDiv _ (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((hDiv _ (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _))
  have hExists:∃ t ∈ m.primeFactors,¬t ∣ sigmaCarrier154 r:=by
    by_contra! H
    have hPd:(∏ t ∈ m.primeFactors,t) ∣ sigmaCarrier154 r := by
      apply Finset.prod_dvd_of_isRelPrime
      · intro a ha b hb hab
        exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
          (Nat.prime_of_mem_primeFactors hb)).mpr hab)
      · exact H
    rw[product156 hm hE] at hPd
    have J:=Nat.le_of_dvd hC.1 hPd
    omega
  obtain ⟨t,ht,hnD⟩:=hExists
  have hTC:t.Coprime (gamma154 r p q*σ 1 m):=
    (Nat.prime_of_mem_primeFactors ht).coprime_iff_not_dvd.mpr
      (fun H=>hnD ((hDiv t (Nat.dvd_of_mem_primeFactors ht)).mp H))
  have hExtra:Extra156 u r s p q m B:=
    ⟨hCard,hSep,hMass,by omega,hSbound,hSbig,hDefNew,hRet,hSlope,hEx,hCm,hG,⟨t,ht,hCprime t ht,hTC⟩⟩
  obtain ⟨hPhiG,hSigmaG⟩:=exact_gcd158 hr hR hp hq hpq.ne hcp hcq hU hAB hCP hCm hCS hS
  obtain ⟨hMres,hCRT,hSU⟩:=cofactor_congruence158 hr hs hrs hR hOddR hp hq hrp hpq hcp hcq
    hU hAB hphi hBM hP hS hCP hCS
  have hCommon (l:ℕ)(hl:l ∣ B)(hc:l ∣ sigmaCarrier154 r):l ∣ 29:=
    common_carrier158 hr hR hOddR ⟨p*q,hBM.symm⟩ hl hc
  have hSres:r^2*s≡6 [MOD (p*q)^2]:=by
    have H:u=(p*q)^2*m:=by rw[hU];ring
    rw[←hAB,H]
    change ((p*q)^2*m+6)%(p*q)^2=6%(p*q)^2
    rw[Nat.mul_comm ((p*q)^2) m,Nat.mul_add_mod_self_right]
  have hCR:((p*q)^2).Coprime (r^2):=by
    have C1:p.Coprime r:=(Nat.coprime_primes hp hr).mpr hrp.ne'
    have C2:q.Coprime r:=(Nat.coprime_primes hq hr).mpr (by omega)
    exact ((C1.mul_left C2).pow_left 2).pow_right 2
  have hSU' (x:ℕ)(hx:r^2*x≡6 [MOD (p*q)^2]):x≡s [MOD (p*q)^2]:=
    Nat.ModEq.cancel_left_of_coprime hCR (hx.trans hSres.symm)
  have hOrder (t:ℕ)(ht:t ∈ m.primeFactors):p   <   t:=by have J:=hSep t ht;omega
  have hCloseOrder (hHi:(p-r)*q   <   2*r*(p-1)) (t:ℕ)(ht:t ∈ m.primeFactors):q   <   t:=
    close_order158 hrp hpq hq hcq ht hLo hHi (hSlope t ht).2.1
  have hSym160:=symmetric_slope160 hR hrp hpq hm hE (by omega:2 ≤ m.primeFactors.card) hB hE1 hP hS
  have hBltM:B < m:=by
    have H:r ≤ sigmaCarrier154 r:=by unfold sigmaCarrier154;omega
    omega
  have hLower160:=lower_slope160 hr hs hrs hR hp hq hpq.ne hcp hcq hm hE hU hAB hphi hsig
    hBltM hE1 hP
  have hSize160:=slope_size160 hR hrp hpq hE1 (by simpa only[mul_assoc] using hLower160)
  obtain ⟨hDP,hDS,hCounts⟩:=dyadic_moments160 hm hOddM hE
  have hWeighted:=weighted_carrier160 hOddR hOddP hOddQ hr.one_le hm hOddM hE hBM hP hS
  have hRoot:=dyadic_root160 hOddR (by omega:0  <  m.primeFactors.card+min (threeClass160 m) (oneClass160 m+1)) hWeighted
  have hWeightedLog:=dyadic_log158 hR hWeighted
  obtain ⟨hQL,hQgap⟩:=upper_gap160 hR hrp hpq hE1 hSize160
  have hCarrierGap:=carrier_gap160 hR hrp hpq hB hBM hE1 hSize160
  have hEight:=cofactor_eight160 hOddR hOddP hOddQ hs8 hU hAB
  obtain ⟨hEven3,hMixGap⟩:=class_parity160 hm hOddM hE hEight
  have hMix (h1:0 < oneClass160 m) (h3:0 < threeClass160 m):2^(m.primeFactors.card+2) ∣ dyadicCarrier158 r:=by
    have I:=hMixGap h1 h3
    have J:m.primeFactors.card+2 ≤ m.primeFactors.card+min (threeClass160 m) (oneClass160 m+1):=Nat.add_le_add_left I _
    exact (pow_dvd_pow 2 J).trans hWeighted
  have hNew:NewExtra160 r p q m B:=⟨hSym160.1,hSym160.2,hLower160,hSize160,hDP,hDS,hCounts,hWeighted,hRoot,hWeightedLog,hQL,hQgap,hCarrierGap,hEight,hEven3,hMix⟩
  have hExact:=exact_extra162 hr4 hOddP hOddQ hR (by omega) (by omega) hm hOddM (by omega) hE hEight hBM hP hS
  have hTern:=ternary_extra164 hr hs hrs hp hq hR hrp hpq hm hE hcp hcq hCard hSep hU hAB hphi hBM hP hS
  obtain ⟨hSupportM,hSupportS⟩:=cofactor_support_mass164 hr.pos hrp hpq hm hE hSep hU hAB
  have hSupportD:=support_defect164 hr hs hrs hR (by omega) hSupportS hAB hphi hsig
  have hSupportGap:=two_square_gap164 hu.pos.ne' hr hs hrs hR hAB hphi hsig hp hq hm hpq.ne hcp hcq hU hE hE0 (by omega) hSupportS
  have hIntGap:=high_support_integer164 (u:=u) (s:=s) hR hOddR hOddP hOddQ hB hBM hSupportGap
  exact ⟨hj,hd,hR,p,q,m,B,hCopy,hB,hQuarter,hBd,hBM,hE1,hGapD,hSigned,hDy,hK,hSharp,hAsym,hP,hS,hCP,hCS,hMres,hCRT,hSU,hCommon,hSres,hSU',hExtra,hPhiG,hSigmaG,hOrder,hCloseOrder,hNew,hExact,hTern,hSupportM,hSupportS,hSupportD,hSupportGap,hIntGap⟩

end Pair78


namespace Pair78

/-- Count-dependent bound for the complementary far-gap branch, without
assuming any upper bound on the second repeated prime. -/
theorem far_gap168 {r p q k:ℕ}(hr:4096 ≤ r)(hrp:r < p)(hpq:p < q)
    (hp: p < 3*r)(hSharp:7*p < 16*r)(hk:4 ≤ k)
    (hE:r*(p+q-1) < p*q)(hFar:(p-r)*q ≤ 4*(p*q-r*(p+q-1)))
    (hGap:(p*q-r*(p+q-1))^2*(p*q)*r^(k+2)+k*(p^3+q^3-1)*r^(k+4)≤
      k*(r^(k+1)+1)*(p*q)^3):
    p-r ≤ 64*k:=by
  let d:=p-r
  let W:=p*q
  let E:=W-r*(p+q-1)
  let Z:=r^(k+1)
  have hr0:0 < r:=by omega
  have hp0:0 < p:=by omega
  have hq0:0 < q:=by omega
  have hd:0 < d:=by dsimp[d];omega
  have hD:d+r=p:=Nat.sub_add_cancel hrp.le
  have hZ:0 < Z:=pow_pos hr0 _
  have hW:0 < W:=Nat.mul_pos hp0 hq0
  have hEeq:E+r*(p+q-1)=W:=Nat.sub_add_cancel hE.le
  have hSlope:d*q=E+r*(p-1):=by
    dsimp[W] at hEeq
    zify[show 1 ≤ p+q by omega,show 1 ≤ p by omega] at hEeq ⊢
    nlinarith only[hEeq,hD]
  have h2:d*q ≤ 4*E:=hFar
  have hS:q^3 ≤ p^3+q^3-1:=by
    have I:0 < p^3:=pow_pos hp0 _
    omega
  have hPow1:r^(k+2)=Z*r:=by dsimp[Z];rw[show k+2=k+1+1 by omega,pow_succ]
  have hPow3:r^(k+4)=Z*r^3:=by dsimp[Z];rw[show k+4=k+1+3 by omega,pow_add]
  change E^2*W*r^(k+2)+k*(p^3+q^3-1)*r^(k+4) ≤ k*(Z+1)*W^3 at hGap
  rw[hPow1,hPow3] at hGap
  have hS' := Nat.mul_le_mul_left (k*r^3*Z) hS
  have hId:p^3=r^3+d*(p^2+p*r+r^2):=by
    calc
      p^3=(p-r+r)^3:=by rw[Nat.sub_add_cancel hrp.le]
      _=r^3+d*(p^2+p*r+r^2):=by
        change (d+r)^3=_
        rw[←hD]
        ring
  have hG:E^2*W*r*Z+k*q^3*r^3*Z ≤ k*p^3*q^3*Z+k*p^3*q^3:=by
    dsimp[W] at hGap ⊢
    nlinarith only[hGap,hS']
  have hG':E^2*W*r*Z ≤ k*d*(p^2+p*r+r^2)*q^3*Z+k*p^3*q^3:=by
    have I:=congrArg (fun x:ℕ=>k*x*q^3*Z) hId
    nlinarith only[hG,I]
  have hp2:4*p^2 ≤ d*r*Z:=by
    have A:p^2 ≤ (3*r)^2:=Nat.pow_le_pow_left hp.le 2
    have B:r^2 ≤ Z:=Nat.pow_le_pow_right hr0 (by omega)
    have C:36*r ≤ r^2:=by nlinarith only[Nat.mul_le_mul_right r (show 36 ≤ r by omega)]
    have D:=Nat.mul_le_mul_left r B
    have F:=Nat.mul_le_mul_right (r*Z) (show 1 ≤ d by omega)
    nlinarith only[A,C,D,F,Nat.mul_le_mul_right r C]
  have hErr:4*k*p^3*q^3 ≤ k*d*p*r*q^3*Z:=by
    have I:=Nat.mul_le_mul_left (k*p*q^3) hp2
    nlinarith only[I]
  have hPoly:4*(p^2+r^2) ≤ 11*p*r:=by
    have h1:(7:ℤ)*((p:ℤ)-r) ≤ 9*r:=by omega
    have h2':(7:ℤ)*(4*(p:ℤ)-7*r) ≤ 15*r:=by omega
    have h3:0 ≤ (p:ℤ)-r:=by omega
    have h4:((p:ℤ)-r)*(4*(p:ℤ)-7*r) ≤ 3*(r:ℤ)^2:=by
      by_cases h:0 ≤ 4*(p:ℤ)-7*r
      · have I:=mul_le_mul h1 h2' (by positivity:0 ≤ 7*(4*(p:ℤ)-7*r)) (by positivity:0 ≤ (9:ℤ)*r)
        nlinarith only[I,sq_nonneg (r:ℤ)]
      · have I:=mul_nonpos_of_nonneg_of_nonpos h3 (by omega:4*(p:ℤ)-7*r ≤ 0)
        nlinarith only[I,sq_nonneg (r:ℤ)]
    exact_mod_cast (show 4*((p:ℤ)^2+(r:ℤ)^2) ≤ 11*p*r by nlinarith only[h4])
  have hP:4*(p^2+p*r+r^2) ≤ 15*p*r:=by nlinarith only[hPoly]
  have hMul:=Nat.mul_le_mul_left (k*d*q^3*Z) hP
  have hG'':4*E^2*W*r*Z ≤ 16*k*d*p*r*q^3*Z:=by
    nlinarith only[hG',hErr,hMul]
  have hSq:=Nat.pow_le_pow_left h2 2
  have hSq' := Nat.mul_le_mul_right (W*r*Z) hSq
  have hG4 := Nat.mul_le_mul_left 4 hG''
  have hCancel:(d*q^3*Z)*(d*p*r) ≤ (d*q^3*Z)*(64*k*p*r):=by
    dsimp[W] at hSq' hG4
    nlinarith only[hSq',hG4]
  have hC:=Nat.le_of_mul_le_mul_left hCancel (Nat.mul_pos (Nat.mul_pos hd (pow_pos hq0 _)) hZ)
  have hFin:(p*r)*d ≤ (p*r)*(64*k):=by nlinarith only[hC]
  exact Nat.le_of_mul_le_mul_left hFin (Nat.mul_pos hp0 hr0)

private theorem fixed_root168 {r a k:ℕ}(hr:Odd r)(ha:Odd a)
    (hD:2^k∣dyadicCarrier158 r)(hA:2^k∣dyadicCarrier158 a)(hLt:a<2^k):
    r%2^k=a:=by
  have E:=dyadic_unique160 hr ha hD hA
  change r%2^k=a%2^k at E
  rwa[Nat.mod_eq_of_lt hLt] at E


private theorem far_polynomial170 {r p d k:ℕ}(hrp:r < p)(hd:0 < d)
    (hpD:p∣d^3+d^2+6*d-6)(h: d ≤ 256*k):r < (256*k+3)^3:=by
  have hPos:0 < d^3+d^2+6*d-6:=by
    have I:0 < d^3:=pow_pos hd _
    have J:6 ≤ 6*d:=by omega
    omega
  have hP:=Nat.le_of_dvd hPos hpD
  have hPoly:d^3+d^2+6*d-6 ≤ (d+3)^3:=by
    have I:d^3+d^2+6*d ≤ (d+3)^3:=by nlinarith
    exact (Nat.sub_le _ _).trans I
  exact hrp.trans_le (hP.trans (hPoly.trans (Nat.pow_le_pow_left (by omega) 3)))

private theorem exp_cutoff170 (j:ℕ):(1024*(48+j)+515)^3 < 2^(47+j):=by
  induction j with
  | zero=>decide
  | succ j ih=>
    have h:4*(1024*(48+(j+1))+515) ≤ 5*(1024*(48+j)+515):=by omega
    have I:=Nat.pow_le_pow_left h 3
    have J:(1024*(48+(j+1))+515)^3 ≤ 2*(1024*(48+j)+515)^3:=by
      have A:64*(1024*(48+(j+1))+515)^3 ≤ 125*(1024*(48+j)+515)^3:=by
        simpa only[mul_pow,show 4^3=64 by decide,show 5^3=125 by decide] using I
      have B:=Nat.mul_le_mul_right ((1024*(48+j)+515)^3) (by decide:125≤128)
      have D:64*(1024*(48+(j+1))+515)^3 ≤ 64*(2*(1024*(48+j)+515)^3):=by
        rw[←Nat.mul_assoc]
        exact A.trans B
      exact Nat.le_of_mul_le_mul_left D (by decide)
    rw[show 47+(j+1)=47+j+1 by omega,pow_succ]
    exact J.trans_lt (by omega)

private theorem far_clog170 {r k:ℕ}(hr:4096 ≤ r)(hk:k < 4*Nat.clog 2 r+2)
    (h:r < (256*k+3)^3):r < 2^48 ∧ k < 190:=by
  let C:=Nat.clog 2 r
  change k < 4*C+2 at hk
  have hbound:r < (1024*C+515)^3:=h.trans_le (Nat.pow_le_pow_left (by omega) 3)
  have hC:C < 48:=by
    by_contra! hC
    obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le hC
    have h1:2^(C-1) < r:=Nat.pow_pred_clog_lt_self (by decide:1 < 2) (by omega:1 < r)
    have h2:=exp_cutoff170 j
    rw[hj,show 48+j-1=47+j by omega] at h1
    rw[hj] at hbound
    omega
  have hR:=Nat.le_pow_clog (by decide:1 < 2) r
  have hLt:2^C < 2^48:=(Nat.pow_lt_pow_iff_right (by decide:1 < 2)).mpr hC
  exact ⟨hR.trans_lt hLt,by omega⟩

private theorem fixed_root170 {r a k:ℕ}(hr:Odd r)(ha:Odd a)
    (hD:2^k∣dyadicCarrier158 r)(hA:2^k∣dyadicCarrier158 a)(hLt:a<2^k):
    r%2^k=a:=fixed_root168 hr ha hD hA hLt

private theorem not_factor170 {r f:ℕ}(hP:r.Prime)(hf:2≤f)(hlt:f<r)(hd:f∣r):False:=by
  have E: f=r:=(Nat.dvd_prime_two_le hP hf).mp hd
  omega

private theorem quotient_index170 {r A M T B:ℕ}(hEq:r%M=A)
    (hR:r<B)(hB:B≤A+M*T):r/M<T:=by
  by_contra! h
  have I:=Nat.mod_add_div r M
  rw[hEq] at I
  have J:=Nat.mul_le_mul_left M h
  omega

set_option maxHeartbeats 3000000 in
private theorem root48_exclude170 {r:ℕ}(ho:Odd r)(hR:r < 111499945432091)(h24:r%24=11)
    (hD:2^48∣dyadicCarrier158 r):False:=by
  have E:r%2^48=97336803917395:=fixed_root170 ho (by decide) hD (by decide) (by decide)
  have I:r < 2^48:=hR.trans_le (by decide)
  rw[Nat.mod_eq_of_lt I] at E
  rw[E] at h24
  norm_num at h24


set_option maxHeartbeats 3000000 in
private theorem root44_exclude170 {r:ℕ}(ho:Odd r)(hR:r < 1634275482139)(h24:r%24=11)
    (hD:2^44∣dyadicCarrier158 r):False:=by
  have E:r%2^44=9375873695315:=fixed_root170 ho (by decide) hD (by decide) (by decide)
  have I:r < 2^44:=hR.trans_le (by decide)
  rw[Nat.mod_eq_of_lt I] at E
  rw[E] at hR
  norm_num at hR


set_option maxHeartbeats 3000000 in
private theorem root40_exclude170 {r:ℕ}(ho:Odd r)(hR:r < 1244031118875)(h24:r%24=11)
    (hD:2^40∣dyadicCarrier158 r):False:=by
  have E:r%2^40=579780673107:=fixed_root170 ho (by decide) hD (by decide) (by decide)
  let t:=r/1099511627776
  have I:579780673107+1099511627776*t=r:=by
    have H:=Nat.mod_add_div r 1099511627776
    rw[show r%1099511627776=579780673107 from E] at H
    exact H
  have hT:t<1:=quotient_index170 (show r%1099511627776=579780673107 from E) hR (by decide)
  have H:t=0:=Nat.lt_one_iff.mp hT
  rw[H] at I
  norm_num at I
  rw[←I] at h24
  norm_num at h24


private theorem root38_cases170 (j:Fin 4):
    let r:ℕ:=30024859219+274877906944*j.val
    r%24≠11 ∨ r%9≠2^(38+1)%9 ∨
      (5∣r ∨ 7∣r ∨ 11∣r ∨ 13∣r ∨ 839∣r):=by
  revert j
  decide

set_option maxHeartbeats 3000000 in
private theorem root38_exclude170 {r:ℕ}(hr:r.Prime)(ho:Odd r)(hR:r < 921451364891)(h24:r%24=11)
    (h9:r%9=2^(38+1)%9)(hD:2^38∣dyadicCarrier158 r):False:=by
  have E:r%2^38=30024859219:=fixed_root170 ho (by decide) hD (by decide) (by decide)
  let t:=r/274877906944
  have I:30024859219+274877906944*t=r:=by
    have H:=Nat.mod_add_div r 274877906944
    rw[show r%274877906944=30024859219 from E] at H
    exact H
  have hT:t<4:=quotient_index170 (show r%274877906944=30024859219 from E) hR (by decide)
  have H:=root38_cases170 ⟨t,hT⟩
  dsimp only at H
  rw[I] at H
  have hBig:839<r:=by
    have H: 30024859219 ≤ r:=by rw[←I];exact Nat.le_add_right _ _
    exact (by decide : 839 < 30024859219).trans_le H
  rcases H with H|H|H
  · exact H h24
  · exact H h9
  · rcases H with H|H|H|H|H
    · exact not_factor170 (f:=5) hr (by decide) ((by decide : 5 ≤ 839).trans_lt hBig) H
    · exact not_factor170 (f:=7) hr (by decide) ((by decide : 7 ≤ 839).trans_lt hBig) H
    · exact not_factor170 (f:=11) hr (by decide) ((by decide : 11 ≤ 839).trans_lt hBig) H
    · exact not_factor170 (f:=13) hr (by decide) ((by decide : 13 ≤ 839).trans_lt hBig) H
    · exact not_factor170 (f:=839) hr (by decide) ((by decide : 839 ≤ 839).trans_lt hBig) H


private theorem root36_cases170 (j:Fin 11):
    let r:ℕ:=30024859219+68719476736*j.val
    r%24≠11 ∨ r%9≠2^(36+1)%9 ∨
      (5∣r ∨ 7∣r ∨ 11∣r ∨ 13∣r ∨ 839∣r):=by
  revert j
  decide

set_option maxHeartbeats 3000000 in
private theorem root36_exclude170 {r:ℕ}(hr:r.Prime)(ho:Odd r)(hR:r < 783522450459)(h24:r%24=11)
    (h9:r%9=2^(36+1)%9)(hD:2^36∣dyadicCarrier158 r):False:=by
  have E:r%2^36=30024859219:=fixed_root170 ho (by decide) hD (by decide) (by decide)
  let t:=r/68719476736
  have I:30024859219+68719476736*t=r:=by
    have H:=Nat.mod_add_div r 68719476736
    rw[show r%68719476736=30024859219 from E] at H
    exact H
  have hT:t<11:=quotient_index170 (show r%68719476736=30024859219 from E) hR (by decide)
  have H:=root36_cases170 ⟨t,hT⟩
  dsimp only at H
  rw[I] at H
  have hBig:839<r:=by
    have H: 30024859219 ≤ r:=by rw[←I];exact Nat.le_add_right _ _
    exact (by decide : 839 < 30024859219).trans_le H
  rcases H with H|H|H
  · exact H h24
  · exact H h9
  · rcases H with H|H|H|H|H
    · exact not_factor170 (f:=5) hr (by decide) ((by decide : 5 ≤ 839).trans_lt hBig) H
    · exact not_factor170 (f:=7) hr (by decide) ((by decide : 7 ≤ 839).trans_lt hBig) H
    · exact not_factor170 (f:=11) hr (by decide) ((by decide : 11 ≤ 839).trans_lt hBig) H
    · exact not_factor170 (f:=13) hr (by decide) ((by decide : 13 ≤ 839).trans_lt hBig) H
    · exact not_factor170 (f:=839) hr (by decide) ((by decide : 839 ≤ 839).trans_lt hBig) H


private theorem root34_cases170 (j:Fin 38):
    let r:ℕ:=12844990035+17179869184*j.val
    r%24≠11 ∨ r%9≠2^(34+1)%9 ∨
      (5∣r ∨ 7∣r ∨ 11∣r ∨ 13∣r ∨ 839∣r):=by
  revert j
  decide

set_option maxHeartbeats 3000000 in
private theorem root34_exclude170 {r:ℕ}(hr:r.Prime)(ho:Odd r)(hR:r < 660093769243)(h24:r%24=11)
    (h9:r%9=2^(34+1)%9)(hD:2^34∣dyadicCarrier158 r):False:=by
  have E:r%2^34=12844990035:=fixed_root170 ho (by decide) hD (by decide) (by decide)
  let t:=r/17179869184
  have I:12844990035+17179869184*t=r:=by
    have H:=Nat.mod_add_div r 17179869184
    rw[show r%17179869184=12844990035 from E] at H
    exact H
  have hT:t<38:=quotient_index170 (show r%17179869184=12844990035 from E) hR (by decide)
  have H:=root34_cases170 ⟨t,hT⟩
  dsimp only at H
  rw[I] at H
  have hBig:839<r:=by
    have H: 12844990035 ≤ r:=by rw[←I];exact Nat.le_add_right _ _
    exact (by decide : 839 < 12844990035).trans_le H
  rcases H with H|H|H
  · exact H h24
  · exact H h9
  · rcases H with H|H|H|H|H
    · exact not_factor170 (f:=5) hr (by decide) ((by decide : 5 ≤ 839).trans_lt hBig) H
    · exact not_factor170 (f:=7) hr (by decide) ((by decide : 7 ≤ 839).trans_lt hBig) H
    · exact not_factor170 (f:=11) hr (by decide) ((by decide : 11 ≤ 839).trans_lt hBig) H
    · exact not_factor170 (f:=13) hr (by decide) ((by decide : 13 ≤ 839).trans_lt hBig) H
    · exact not_factor170 (f:=839) hr (by decide) ((by decide : 839 ≤ 839).trans_lt hBig) H


theorem far_support170 {r k:ℕ}(hr:r.Prime)(hr24:r%24=11)
    (hR:4096 ≤ r)(hk:k < 4*Nat.clog 2 r+2)(he:Even k)
    (h9:r%9=2^(k+1)%9)(hD:2^k∣dyadicCarrier158 r)(h:r < (256*k+3)^3):k ≤ 32:=by
  have ho:Odd r:=Nat.odd_iff.mpr (by omega)
  obtain ⟨j,hj⟩:=he
  have hK0:k < 190:=(far_clog170 hR hk h).2
  have hK48:k < 48:=by
    by_contra! hK
    have I:2^48∣dyadicCarrier158 r:=(pow_dvd_pow 2 hK).trans hD
    have J:r < (256*188+3)^3:=h.trans_le (Nat.pow_le_pow_left (show 256*k+3 ≤ 256*188+3 by omega) 3)
    exact root48_exclude170 ho J hr24 I
  have hK44:k < 44:=by
    by_contra! hK
    have I:2^44∣dyadicCarrier158 r:=(pow_dvd_pow 2 hK).trans hD
    have J:r < (256*46+3)^3:=h.trans_le (Nat.pow_le_pow_left (show 256*k+3 ≤ 256*46+3 by omega) 3)
    exact root44_exclude170 ho J hr24 I
  have hK40:k < 40:=by
    by_contra! hK
    have I:2^40∣dyadicCarrier158 r:=(pow_dvd_pow 2 hK).trans hD
    have J:r < (256*42+3)^3:=h.trans_le (Nat.pow_le_pow_left (show 256*k+3 ≤ 256*42+3 by omega) 3)
    exact root40_exclude170 ho J hr24 I
  have hK38:k < 38:=by
    by_contra! hK
    have hEq:k=38:=by omega
    rw[hEq] at h h9 hD
    exact root38_exclude170 hr ho h hr24 h9 hD
  have hK36:k < 36:=by
    by_contra! hK
    have hEq:k=36:=by omega
    rw[hEq] at h h9 hD
    exact root36_exclude170 hr ho h hr24 h9 hD
  have hK34:k < 34:=by
    by_contra! hK
    have hEq:k=34:=by omega
    rw[hEq] at h h9 hD
    exact root34_exclude170 hr ho h hr24 h9 hD
  omega

private structure GapRow170 where
  root : ℕ
  residue : ℕ
  inverse : ℕ
  factors : List ℕ

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private def rows170 : List (List GapRow170) := [
  [⟨3,41,41,[47]⟩, ⟨3,47,47,[17, 19]⟩, ⟨3,5,29,[7, 149]⟩, ⟨3,11,35,[2423]⟩, ⟨3,17,17,[4679]⟩, ⟨3,23,23,[23, 349]⟩, ⟨3,29,5,[11, 1153]⟩, ⟨3,35,11,[13, 1451]⟩, ⟨3,41,41,[26783]⟩, ⟨3,47,47,[7, 5237]⟩, ⟨3,5,29,[53, 919]⟩, ⟨3,11,35,[233, 271]⟩, ⟨3,17,17,[181, 443]⟩, ⟨3,23,23,[100043]⟩, ⟨3,29,5,[122939]⟩, ⟨3,35,11,[149087]⟩],
  [⟨3,41,41,[7, 7, 7, 521]⟩, ⟨3,47,47,[11, 19273]⟩, ⟨3,5,29,[17, 107, 137]⟩, ⟨3,11,35,[353, 823]⟩, ⟨3,17,17,[13, 19, 1361]⟩, ⟨3,23,23,[386363]⟩, ⟨3,29,5,[173, 2551]⟩, ⟨3,35,11,[7, 101, 709]⟩, ⟨3,41,41,[29, 19531]⟩, ⟨3,47,47,[636947]⟩, ⟨3,5,29,[311, 2293]⟩, ⟨3,11,35,[59, 13477]⟩, ⟨3,17,17,[11, 23, 3491]⟩, ⟨3,23,23,[101, 9679]⟩, ⟨3,29,5,[7, 154061]⟩, ⟨3,35,11,[43, 27581]⟩],
  [⟨3,41,41,[1300463]⟩, ⟨3,47,47,[13, 109391]⟩, ⟨3,5,29,[829, 1871]⟩, ⟨3,11,35,[17, 37, 2683]⟩, ⟨3,17,17,[317, 5779]⟩, ⟨3,23,23,[7, 467, 607]⟩, ⟨3,29,5,[2144843]⟩, ⟨3,35,11,[11, 19, 11071]⟩, ⟨3,41,41,[2491487]⟩, ⟨3,47,47,[1567, 1709]⟩, ⟨3,5,29,[641, 4483]⟩, ⟨3,11,35,[3078503]⟩, ⟨3,17,17,[7, 470417]⟩, ⟨3,23,23,[73, 48179]⟩, ⟨3,29,5,[13, 288551]⟩, ⟨3,35,11,[47, 85009]⟩],
  [⟨3,41,41,[4250063]⟩, ⟨3,47,47,[4515299]⟩, ⟨3,5,29,[11, 435577]⟩, ⟨3,11,35,[7, 23, 31543]⟩, ⟨3,17,17,[17, 359, 881]⟩, ⟨3,23,23,[29, 196087]⟩, ⟨3,29,5,[6007979]⟩, ⟨3,35,11,[281, 22567]⟩, ⟨3,41,41,[6686783]⟩, ⟨3,47,47,[127, 55469]⟩, ⟨3,5,29,[7, 19, 197, 283]⟩, ⟨3,11,35,[13, 599843]⟩, ⟨3,17,17,[8194007]⟩, ⟨3,23,23,[11, 782113]⟩, ⟨3,29,5,[9025883]⟩, ⟨3,35,11,[53, 178531]⟩],
  [⟨3,41,41,[71, 139609]⟩, ⟨3,47,47,[7, 7, 421, 503]⟩, ⟨3,5,29,[10854803]⟩, ⟨3,11,35,[11347703]⟩, ⟨3,17,17,[11855303]⟩, ⟨3,23,23,[17, 103, 7069]⟩, ⟨3,29,5,[3557, 3631]⟩, ⟨3,35,11,[13468463]⟩, ⟨3,41,41,[7, 11, 13, 37, 379]⟩, ⟨3,47,47,[83, 176161]⟩, ⟨3,5,29,[23, 43, 15391]⟩, ⟨3,11,35,[107, 148021]⟩, ⟨3,17,17,[1303, 12641]⟩, ⟨3,23,23,[19, 901097]⟩, ⟨3,29,5,[17787323]⟩, ⟨3,35,11,[7, 2638697]⟩],
  [⟨3,41,41,[19171727]⟩, ⟨3,47,47,[19890083]⟩, ⟨3,5,29,[29, 811, 877]⟩, ⟨3,11,35,[11, 1943653]⟩, ⟨3,17,17,[22152359]⟩, ⟨3,23,23,[13, 1764839]⟩, ⟨3,29,5,[7, 17, 17, 59, 199]⟩, ⟨3,35,11,[24579983]⟩, ⟨3,41,41,[353, 72031]⟩, ⟨3,47,47,[631, 41669]⟩, ⟨3,5,29,[2909, 9343]⟩, ⟨3,11,35,[28084103]⟩, ⟨3,17,17,[2131, 13613]⟩, ⟨3,23,23,[7, 4279229]⟩, ⟨3,29,5,[11, 11, 47, 5437]⟩, ⟨3,35,11,[251, 317, 401]⟩],
  [⟨3,41,41,[19, 1732277]⟩, ⟨3,47,47,[23, 1475701]⟩, ⟨3,5,29,[13, 2691551]⟩, ⟨3,11,35,[383, 94153]⟩, ⟨3,17,17,[7, 107, 49603]⟩, ⟨3,23,23,[38266523]⟩, ⟨3,29,5,[39402443]⟩, ⟨3,35,11,[17, 2385919]⟩, ⟨3,41,41,[641, 65119]⟩, ⟨3,47,47,[11, 3904057]⟩, ⟨3,5,29,[44170883]⟩, ⟨3,11,35,[7, 6488609]⟩, ⟨3,17,17,[46692983]⟩, ⟨3,23,23,[37, 691, 1877]⟩, ⟨3,29,5,[49309307]⟩, ⟨3,35,11,[13, 29, 134359]⟩],
  [⟨3,41,41,[52021583]⟩, ⟨3,47,47,[53414243]⟩, ⟨3,5,29,[7, 7, 439, 2549]⟩, ⟨3,11,35,[19, 2961773]⟩, ⟨3,17,17,[11, 53, 99041]⟩, ⟨3,23,23,[43, 277, 4973]⟩, ⟨3,29,5,[73, 832211]⟩, ⟨3,35,11,[2957, 21067]⟩, ⟨3,41,41,[17, 23, 163337]⟩, ⟨3,47,47,[7, 9351509]⟩, ⟨3,5,29,[4133, 16231]⟩, ⟨3,11,35,[68731463]⟩, ⟨3,17,17,[13, 101, 53623]⟩, ⟨3,23,23,[107, 673921]⟩, ⟨3,29,5,[73839323]⟩, ⟨3,35,11,[11, 1759, 3907]⟩],
  [⟨3,41,41,[7, 631, 17519]⟩, ⟨3,47,47,[79194179]⟩, ⟨3,5,29,[101, 317, 2531]⟩, ⟨3,11,35,[229, 362027]⟩, ⟨3,17,17,[84801863]⟩, ⟨3,23,23,[881, 98443]⟩, ⟨3,29,5,[19, 151, 30911]⟩, ⟨3,35,11,[7, 71, 182431]⟩, ⟨3,41,41,[92682143]⟩, ⟨3,47,47,[13, 13, 17, 32971]⟩, ⟨3,5,29,[11, 8799913]⟩, ⟨3,11,35,[98902439]⟩, ⟨3,17,17,[29, 313, 11131]⟩, ⟨3,23,23,[47, 2195749]⟩, ⟨3,29,5,[7, 15056429]⟩, ⟨3,35,11,[23, 4679161]⟩],
  [⟨3,41,41,[1933, 56843]⟩, ⟨3,47,47,[59, 157, 12109]⟩, ⟨3,5,29,[37, 37, 241, 347]⟩, ⟨3,11,35,[239, 433, 1129]⟩, ⟨3,17,17,[197, 607, 997]⟩, ⟨3,23,23,[7, 11, 883, 1789]⟩, ⟨3,29,5,[13, 9544919]⟩, ⟨3,35,11,[149, 849427]⟩, ⟨3,41,41,[197, 655219]⟩, ⟨3,47,47,[19, 499, 13883]⟩, ⟨3,5,29,[17, 7894387]⟩, ⟨3,11,35,[137, 307, 3253]⟩, ⟨3,17,17,[7, 83, 240043]⟩, ⟨3,23,23,[142145963]⟩, ⟨3,29,5,[144861083]⟩, ⟨3,35,11,[147610559]⟩],
  [⟨3,41,41,[11, 43, 317959]⟩, ⟨3,47,47,[349, 439007]⟩, ⟨3,5,29,[156067283]⟩, ⟨3,11,35,[7, 7, 13, 249539]⟩, ⟨3,17,17,[161880839]⟩, ⟨3,23,23,[251, 656737]⟩, ⟨3,29,5,[23, 431, 16931]⟩, ⟨3,35,11,[293, 583171]⟩, ⟨3,41,41,[1951, 89153]⟩, ⟨3,47,47,[29, 53, 229, 503]⟩, ⟨19,149,125,[7, 25740581]⟩, ⟨19,155,83,[11, 17, 980549]⟩, ⟨19,161,161,[19, 103, 95339]⟩, ⟨19,167,23,[189831563]⟩, ⟨19,173,101,[193122299]⟩, ⟨19,179,59,[196450847]⟩],
  [⟨19,185,137,[13, 15370571]⟩, ⟨19,191,191,[7, 29031749]⟩, ⟨19,5,77,[206665523]⟩, ⟨19,11,35,[210147479]⟩, ⟨19,17,113,[1607, 132961]⟩, ⟨19,23,167,[1069, 203207]⟩, ⟨19,29,53,[11, 107, 373, 503]⟩, ⟨19,35,11,[37, 6066659]⟩, ⟨19,41,89,[7, 127, 353, 727]⟩, ⟨19,47,143,[231863507]⟩, ⟨19,53,29,[839, 280837]⟩, ⟨19,59,179,[6037, 39659]⟩, ⟨19,65,65,[17, 47, 304457]⟩, ⟨19,71,119,[13, 23, 826561]⟩, ⟨19,77,5,[251063387]⟩, ⟨19,83,155,[7, 19, 73, 26267]⟩],
  [⟨19,89,41,[259030703]⟩, ⟨19,95,95,[11, 181, 229, 577]⟩, ⟨19,101,173,[267164819]⟩, ⟨19,107,131,[173, 1568179]⟩, ⟨19,113,17,[211, 1305533]⟩, ⟨19,119,71,[251, 1114273]⟩, ⟨19,125,149,[7, 29, 1398721]⟩, ⟨19,131,107,[4447, 64817]⟩, ⟨19,137,185,[292585247]⟩, ⟨19,143,47,[6829, 43487]⟩, ⟨19,149,125,[13, 23184911]⟩, ⟨19,155,83,[43, 7113461]⟩, ⟨19,161,161,[11, 59, 478271]⟩, ⟨19,167,23,[7, 17, 2646733]⟩, ⟨19,173,101,[71, 277, 16249]⟩, ⟨19,179,59,[107, 1031, 2939]⟩],
  [⟨19,185,137,[328919183]⟩, ⟨19,191,191,[883, 377873]⟩, ⟨19,5,77,[19, 2579, 6907]⟩, ⟨19,11,35,[269, 1276147]⟩, ⟨19,17,113,[7, 7, 23, 308929]⟩, ⟨19,23,167,[353088443]⟩, ⟨19,29,53,[358060139]⟩, ⟨19,35,11,[11, 11, 13, 230819]⟩, ⟨19,41,89,[5813, 63331]⟩, ⟨19,47,143,[373254803]⟩, ⟨19,53,29,[378413603]⟩, ⟨19,59,179,[7, 54802817]⟩, ⟨19,65,65,[37, 10510091]⟩, ⟨19,71,119,[4649, 84787]⟩, ⟨19,77,5,[17, 53, 443423]⟩, ⟨19,83,155,[404921663]⟩],
  [⟨19,89,41,[431, 952129]⟩, ⟨19,95,95,[101, 811, 5077]⟩, ⟨19,101,173,[7, 11, 5472799]⟩, ⟨19,107,131,[29, 14724067]⟩, ⟨19,113,17,[13, 33279971]⟩, ⟨19,119,71,[19, 23070041]⟩, ⟨19,125,149,[16477, 26951]⟩, ⟨19,131,107,[101, 4454083]⟩, ⟨19,137,185,[107, 4258909]⟩, ⟨19,143,47,[7, 10159, 6491]⟩, ⟨19,149,125,[467536259]⟩, ⟨19,155,83,[23, 47, 438047]⟩, ⟨19,161,161,[479572343]⟩, ⟨19,167,23,[11, 4649, 9497]⟩, ⟨19,173,101,[349, 1409207]⟩, ⟨19,179,59,[17, 83, 352949]⟩],
  [⟨19,185,137,[7, 311, 231631]⟩, ⟨19,191,191,[13, 39274031]⟩, ⟨19,5,77,[516916403]⟩, ⟨19,11,35,[2803, 186701]⟩, ⟨19,17,113,[233, 2273743]⟩, ⟨19,23,167,[536294267]⟩, ⟨19,29,53,[43, 12624641]⟩, ⟨19,35,11,[7, 78496889]⟩, ⟨19,41,89,[11, 19, 19, 140053]⟩, ⟨19,47,143,[45077, 12487]⟩, ⟨19,53,29,[797, 714751]⟩, ⟨19,59,179,[12227, 47149]⟩, ⟨19,65,65,[583379543]⟩, ⟨19,71,119,[7573, 77951]⟩, ⟨19,77,5,[7, 13, 401, 16369]⟩, ⟨19,83,155,[197, 3067891]⟩],
  [⟨83,89,233,[17, 29, 587, 2113]⟩, ⟨83,95,671,[37, 16720199]⟩, ⟨83,101,365,[23, 27211621]⟩, ⟨83,107,323,[11, 57558469]⟩, ⟨83,113,401,[640475207]⟩, ⟨83,119,71,[7, 7, 2593, 5099]⟩, ⟨83,125,725,[619, 1058657]⟩, ⟨83,131,299,[59, 11234077]⟩, ⟨83,137,185,[73, 9183143]⟩, ⟨83,143,623,[587, 1155001]⟩, ⟨83,149,701,[2713, 252731]⟩, ⟨83,155,659,[13, 19, 541, 5189]⟩, ⟨83,161,353,[7, 100168529]⟩, ⟨83,167,23,[709027019]⟩, ⟨83,173,293,[11, 487, 133831]⟩, ⟨83,179,635,[724896863]⟩],
  [⟨83,185,137,[732919823]⟩, ⟨83,191,575,[17, 4243, 10273]⟩, ⟨83,197,269,[277, 809, 3343]⟩, ⟨83,203,227,[7, 53, 103, 19819]⟩, ⟨83,209,305,[765603623]⟩, ⟨83,215,743,[71, 569, 19157]⟩, ⟨83,221,629,[4337, 180379]⟩, ⟨83,227,203,[23041, 34319]⟩, ⟨83,233,89,[13, 61480379]⟩, ⟨83,239,527,[11, 23, 1583, 2017]⟩, ⟨83,245,605,[7, 47, 271, 9157]⟩, ⟨83,251,563,[34499, 23917]⟩, ⟨83,257,257,[833857559]⟩, ⟨83,263,695,[29, 151, 199, 967]⟩, ⟨83,269,197,[19, 419, 106963]⟩, ⟨83,275,539,[860462783]⟩],
  [⟨83,281,41,[869455343]⟩, ⟨83,287,479,[7, 43, 107, 27277]⟩, ⟨83,293,173,[17, 52213411]⟩, ⟨83,299,131,[1213, 739331]⟩, ⟨83,305,209,[11, 137, 727, 827]⟩, ⟨83,311,647,[13, 70412231]⟩, ⟨83,317,533,[37, 449, 55663]⟩, ⟨83,323,107,[18401, 50767]⟩, ⟨83,329,761,[7, 3469, 38861]⟩, ⟨83,335,431,[953223923]⟩, ⟨83,341,509,[962850563]⟩, ⟨83,347,467,[1051, 925349]⟩, ⟨83,353,161,[149, 6592603]⟩, ⟨83,359,599,[311, 3190093]⟩, ⟨83,365,101,[157, 6382199]⟩, ⟨83,371,443,[7, 11, 13142299]⟩],
  [⟨83,377,713,[23, 44433673]⟩, ⟨83,383,383,[19, 1051, 51683]⟩, ⟨83,389,77,[13, 13, 6166907]⟩, ⟨83,395,35,[17, 1553, 39863]⟩, ⟨83,401,113,[10657, 99719]⟩, ⟨83,407,551,[887, 1209757]⟩, ⟨83,413,437,[7, 7, 701, 31543]⟩, ⟨83,419,11,[127, 8613809]⟩, ⟨83,425,665,[1104504383]⟩, ⟨83,431,335,[1567, 711629]⟩, ⟨83,437,413,[11, 29, 107, 32983]⟩, ⟨83,443,371,[1136562887]⟩, ⟨83,449,65,[1147385303]⟩, ⟨83,455,503,[7, 4013, 41233]⟩, ⟨83,461,5,[1169235803]⟩, ⟨83,467,347,[13, 90789563]⟩],
  [⟨83,473,617,[1191361967]⟩, ⟨83,479,287,[1202528963]⟩, ⟨83,485,749,[59, 59, 83, 4201]⟩, ⟨83,491,707,[1225071863]⟩, ⟨83,497,17,[7, 17, 19, 546859]⟩, ⟨83,503,455,[11, 113444977]⟩, ⟨83,509,341,[101, 12469423]⟩, ⟨83,515,683,[23, 55260841]⟩, ⟨83,521,569,[53, 1069, 22639]⟩, ⟨83,527,239,[47, 27540157]⟩, ⟨83,533,317,[1306188227]⟩, ⟨83,539,275,[7, 37, 337, 15101]⟩, ⟨83,545,737,[13, 43, 101, 23557]⟩, ⟨83,551,407,[1342020683]⟩, ⟨83,557,677,[1354108859]⟩, ⟨83,563,251,[7019, 194653]⟩],
  [⟨83,569,521,[11, 11, 281, 40543]⟩, ⟨83,575,191,[73, 311, 61261]⟩, ⟨83,581,653,[7, 200455349]⟩, ⟨83,587,611,[107, 13230277]⟩, ⟨83,593,689,[13187, 108301]⟩, ⟨595,599,359,[17, 283, 299473]⟩, ⟨595,605,2549,[1453437803]⟩, ⟨595,611,2891,[19, 29, 29, 91757]⟩, ⟨595,617,473,[6421, 230339]⟩, ⟨595,623,143,[7, 13, 197, 83221]⟩, ⟨595,629,2525,[251, 5995513]⟩, ⟨595,635,179,[11, 389, 354737]⟩, ⟨595,641,1409,[71, 2011, 10723]⟩, ⟨595,647,1847,[197, 7838767]⟩, ⟨595,653,2117,[23, 5623, 12043]⟩, ⟨595,659,923,[5107, 307589]⟩],
  [⟨595,665,425,[7, 226325849]⟩, ⟨595,671,2399,[317, 1277, 3947]⟩, ⟨595,677,1325,[349, 457, 10103]⟩, ⟨595,683,2051,[8291, 195997]⟩, ⟨595,689,593,[1097, 1493839]⟩, ⟨595,695,1799,[1652548763]⟩, ⟨595,701,149,[11, 13, 17, 685493]⟩, ⟨595,707,491,[7, 7, 7, 4899113]⟩, ⟨595,713,1913,[229, 7399283]⟩, ⟨595,719,47,[1708553843]⟩, ⟨595,725,1661,[19, 787, 115211]⟩, ⟨595,731,2387,[1737024743]⟩, ⟨595,737,1313,[1751378039]⟩, ⟨595,743,215,[1765810187]⟩, ⟨595,749,2789,[7, 4441, 57269]⟩, ⟨595,755,1595,[1794911903]⟩],
  [⟨595,761,1865,[37, 173, 282703]⟩, ⟨595,767,2303,[11, 727, 228127]⟩, ⟨595,773,461,[1013, 1815559]⟩, ⟨595,779,1187,[13, 142620851]⟩, ⟨595,785,497,[29, 353, 182579]⟩, ⟨595,791,167,[7, 23, 11702683]⟩, ⟨595,797,821,[181, 10493279]⟩, ⟨595,803,1163,[17, 17, 43, 154061]⟩, ⟨595,809,281,[47, 41060209]⟩, ⟨595,815,3023,[35317, 55079]⟩, ⟨595,821,797,[103, 709, 26849]⟩, ⟨595,827,1523,[1976260679]⟩, ⟨595,833,1217,[7, 11, 25868851]⟩, ⟨595,839,1655,[19, 53, 59, 33791]⟩, ⟨595,845,389,[2023430363]⟩, ⟨595,851,2267,[401, 5085583]⟩],
  [⟨595,857,233,[13, 158099243]⟩, ⟨595,863,2207,[641, 3231427]⟩, ⟨595,869,2669,[239, 8734237]⟩, ⟨595,875,323,[7, 241, 1247009]⟩, ⟨595,881,401,[2120009543]⟩, ⟨595,887,1607,[2136398939]⟩, ⟨595,893,1493,[3259, 660593]⟩, ⟨595,899,1835,[11, 197220973]⟩, ⟨595,905,1721,[17, 128592559]⟩, ⟨595,911,2927,[12611, 174673]⟩, ⟨595,917,3005,[7, 277, 1144721]⟩, ⟨595,923,659,[13163, 169909]⟩, ⟨595,929,1121,[23, 107, 915683]⟩, ⟨595,935,23,[13, 431, 405241]⟩, ⟨595,941,1061,[229, 9990047]⟩, ⟨595,947,2939,[2304962399]⟩],
  [⟨595,953,1673,[19, 122225813]⟩, ⟨595,959,2111,[7, 29, 11525641]⟩, ⟨595,965,1805,[11, 853, 251221]⟩, ⟨595,971,2531,[10657, 222839]⟩, ⟨595,977,305,[2392471079]⟩, ⟨595,983,3047,[37, 83, 784837]⟩, ⟨595,989,2165,[3889, 624347]⟩, ⟨595,995,2507,[211, 2749, 4217]⟩, ⟨595,1001,89,[7, 7, 50286767]⟩, ⟨595,1007,2831,[17, 146009827]⟩, ⟨595,1013,2141,[13, 73, 2634743]⟩, ⟨595,1019,2867,[359, 7015777]⟩, ⟨595,1025,1025,[317, 317, 25247]⟩, ⟨595,1031,1463,[11, 1063, 218551]⟩, ⟨595,1037,1733,[2574077339]⟩, ⟨595,1043,539,[7, 370389641]⟩],
  [⟨595,1049,41,[251, 10404253]⟩, ⟨595,1055,2015,[2630297603]⟩, ⟨595,1061,941,[43, 61609721]⟩, ⟨595,1067,1667,[19, 23, 23, 71, 3739]⟩, ⟨595,1073,209,[407233, 6599]⟩, ⟨595,1079,1415,[107, 461, 54869]⟩, ⟨595,1085,2837,[7, 229, 1700441]⟩, ⟨595,1091,107,[13, 47, 709, 6337]⟩, ⟨595,1097,1529,[11, 251331709]⟩, ⟨595,1103,2735,[2784207347]⟩, ⟨3667,10325,1277,[17, 164932819]⟩, ⟨3667,10331,2003,[101, 27956443]⟩, ⟨3667,10337,7073,[2447, 1162009]⟩, ⟨3667,10343,9047,[7, 137, 2985781]⟩, ⟨3667,10349,8549,[29, 99427063]⟩, ⟨3667,10355,7355,[2903498783]⟩],
  [⟨3667,10361,4553,[857, 3411559]⟩, ⟨3667,10367,1919,[101, 761, 38303]⟩, ⟨3667,10373,77,[53, 1217, 45959]⟩, ⟨3667,10379,3875,[11, 3137, 86501]⟩, ⟨3667,10385,6257,[7, 13, 151, 218723]⟩, ⟨3667,10391,5927,[3026149883]⟩, ⟨3667,10397,3509,[19, 127, 1262711]⟩, ⟨3667,10403,6923,[1103, 2781313]⟩, ⟨3667,10409,2969,[59, 8753, 5981]⟩, ⟨3667,10415,11855,[353, 8809651]⟩, ⟨3667,10421,9629,[23, 37, 3679153]⟩, ⟨3667,10427,7283,[7, 17, 26489137]⟩, ⟨3667,10433,10049,[3173551319]⟩, ⟨3667,10439,10487,[3194991467]⟩, ⟨3667,10445,9221,[11, 107, 2732819]⟩, ⟨3667,10451,8027,[317, 10215019]⟩],
  [⟨3667,10457,5993,[251, 463, 28051]⟩, ⟨3667,10463,4895,[13, 149, 1694227]⟩, ⟨3667,10469,5357,[7, 9277, 50873]⟩, ⟨3667,10475,12227,[379, 8774837]⟩, ⟨3667,10481,6161,[197, 16993819]⟩, ⟨3667,10487,10439,[313, 10766771]⟩, ⟨3667,10493,1109,[3392314379]⟩, ⟨3667,10499,10667,[443, 7708189]⟩, ⟨3667,10505,1337,[2351, 1462033]⟩, ⟨3667,10511,5615,[7, 7, 11, 11, 19, 30713]⟩, ⟨3667,10517,11837,[1279, 2722877]⟩, ⟨3667,10523,6419,[29, 157, 769903]⟩, ⟨3667,10529,6881,[17, 293, 708347]⟩, ⟨3667,10535,5783,[43, 3119, 26479]⟩, ⟨3667,10541,3749,[13, 307, 895613]⟩, ⟨3667,10547,2555,[3597598943]⟩],
  [⟨3667,10553,1289,[7, 517272377]⟩, ⟨3667,10559,1727,[23, 2729, 58061]⟩, ⟨3667,10565,4493,[877, 4182239]⟩, ⟨3667,10571,2147,[3691433303]⟩, ⟨3667,10577,12209,[11, 337740373]⟩, ⟨3667,10583,8807,[2713, 1378163]⟩, ⟨3667,10589,4853,[47, 80061061]⟩, ⟨3667,10595,8267,[7, 540983609]⟩, ⟨3667,10601,5849,[701, 877, 6199]⟩, ⟨3667,10607,5519,[593, 6467491]⟩, ⟨3667,10613,7901,[23297, 165667]⟩, ⟨3667,10619,11699,[13, 13, 13, 773, 2287]⟩, ⟨3667,10625,9857,[19, 3623, 56779]⟩, ⟨3667,10631,7223,[17, 233, 992963]⟩, ⟨3667,10637,4421,[7, 565408589]⟩, ⟨3667,10643,3227,[11, 37, 9785497]⟩],
  [⟨3667,10649,2729,[269, 14898283]⟩, ⟨3667,10655,4703,[103, 39152261]⟩, ⟨3667,10661,9773,[383, 10594861]⟩, ⟨3667,10667,10499,[73, 277, 201923]⟩, ⟨3667,10673,12113,[199, 20645441]⟩, ⟨3667,10679,1031,[7, 590557901]⟩, ⟨3667,10685,2453,[421, 9879983]⟩, ⟨3667,10691,12011,[53, 78965011]⟩, ⟨3667,10697,4217,[13, 23, 29, 83, 5851]⟩, ⟨3667,10703,11567,[15569, 272131]⟩, ⟨3667,10709,10109,[11, 71, 1439, 3793]⟩, ⟨3667,10715,10835,[4288892903]⟩, ⟨3667,10721,6689,[7, 616442129]⟩, ⟨3667,10727,2519,[347, 1823, 6863]⟩, ⟨3667,10733,11237,[17, 256930507]⟩, ⟨3667,10739,10043,[19, 231281093]⟩],
  [⟨3667,10745,10313,[401, 11024863]⟩, ⟨3667,10751,1535,[4447706723]⟩, ⟨3667,10757,8909,[20231, 221173]⟩, ⟨3667,10763,419,[7, 59, 2953, 3691]⟩, ⟨3667,10769,5873,[701, 6460147]⟩, ⟨3667,10775,11687,[11, 13, 31858261]⟩, ⟨3667,10781,6197,[4583008043]⟩, ⟨3667,10787,9611,[107, 43087789]⟩, ⟨3667,10793,8729,[43, 467, 230959]⟩, ⟨3667,10799,11471,[4665491027]⟩, ⟨3667,10805,6173,[7, 7, 95779667]⟩, ⟨3667,10811,3827,[1039, 4543817]⟩, ⟨3667,10817,9665,[2549, 1863067]⟩, ⟨3667,10823,3959,[1811, 2637769]⟩, ⟨3667,10829,11909,[349, 13768343]⟩, ⟨3667,10835,10715,[17, 23, 12361673]⟩],
  [⟨15955,35417,24041,[11, 2729, 161957]⟩, ⟨15955,35423,4511,[7, 16087, 43427]⟩, ⟨15955,35429,38765,[13, 19, 2089, 9533]⟩, ⟨15955,35435,21059,[4947572087]⟩, ⟨15955,35441,30353,[37, 631, 213149]⟩, ⟨15955,35447,28487,[29, 47, 3672281]⟩, ⟨15955,35453,16085,[5034360203]⟩, ⟨15955,35459,37931,[14081, 359599]⟩, ⟨15955,35465,19385,[7, 607, 1198583]⟩, ⟨15955,35471,5231,[21193, 241691]⟩, ⟨15955,35477,45245,[1693, 3042911]⟩, ⟨15955,35483,2963,[11, 471022933]⟩, ⟨15955,35489,6497,[5210969399]⟩, ⟨15955,35495,48407,[6091, 860417]⟩, ⟨15955,35501,43301,[5270744123]⟩, ⟨15955,35507,29819,[7, 13, 58250573]⟩],
  [⟨15955,35513,7049,[17, 101, 107, 29017]⟩, ⟨15955,35519,25919,[751, 7138829]⟩, ⟨15955,35525,25613,[32303, 166909]⟩, ⟨15955,35531,35555,[743, 7297681]⟩, ⟨15955,35537,36401,[5452807463]⟩, ⟨15955,35543,2279,[19, 288608057]⟩, ⟨15955,35549,7541,[7, 11, 23, 101, 30829]⟩, ⟨15955,35555,35531,[5545390607]⟩, ⟨15955,35561,11609,[3739, 1491437]⟩, ⟨15955,35567,41999,[353, 521, 30491]⟩, ⟨15955,35573,4445,[5639015843]⟩, ⟨15955,35579,45107,[5670456839]⟩, ⟨15955,35585,46337,[13, 53, 8275783]⟩, ⟨15955,35591,12983,[7, 173, 4734673]⟩, ⟨15955,35597,31685,[197, 29266399]⟩, ⟨15955,35603,30491,[5797389503]⟩],
  [⟨15955,35609,8489,[5829415919]⟩, ⟨15955,35615,28895,[11, 17, 31345241]⟩, ⟨15955,35621,6317,[29, 197, 881, 1171]⟩, ⟨15955,35627,7043,[43, 137818661]⟩, ⟨15955,35633,11729,[7, 851243009]⟩, ⟨15955,35639,6791,[2843, 2107393]⟩, ⟨15955,35645,42005,[6024054347]⟩, ⟨15955,35651,39275,[277, 311, 70309]⟩, ⟨15955,35657,22265,[19, 587, 546031]⟩, ⟨15955,35663,11183,[13, 37, 107, 271, 439]⟩, ⟨15955,35669,6653,[93683, 65713]⟩, ⟨15955,35675,44243,[7, 7, 181, 373, 1871]⟩, ⟨15955,35681,6305,[11, 73, 7749661]⟩, ⟨15955,35687,8279,[23, 272023981]⟩, ⟨15955,35693,13925,[59, 106614337]⟩, ⟨15955,35699,37307,[6324060959]⟩],
  [⟨15955,35705,28361,[6357997007]⟩, ⟨15955,35711,13439,[71, 90028933]⟩, ⟨15955,35717,30029,[7, 17, 54001957]⟩, ⟨15955,35723,33827,[15511, 416513]⟩, ⟨15955,35729,5489,[47, 138190537]⟩, ⟨15955,35735,42023,[127, 51413381]⟩, ⟨15955,35741,21173,[13, 137, 3685663]⟩, ⟨15955,35747,11,[11, 827, 725399]⟩, ⟨15955,35753,2201,[503, 13188601]⟩, ⟨15955,35759,11087,[7, 952700117]⟩, ⟨15955,35765,2717,[10313, 650059]⟩, ⟨15955,35771,371,[19, 83, 4273519]⟩, ⟨15955,35777,33857,[20681, 327583]⟩, ⟨15955,35783,34295,[6810272363]⟩, ⟨15955,35789,39173,[40343, 169693]⟩, ⟨15955,35795,1115,[29, 9679, 24517]⟩],
  [⟨15955,35801,17513,[7, 1117, 884717]⟩, ⟨15955,35807,28703,[146309, 47527]⟩, ⟨15955,35813,47597,[11, 11, 57766763]⟩, ⟨15955,35819,17603,[13, 17, 31792099]⟩, ⟨15955,35825,17681,[23, 433, 709153]⟩, ⟨15955,35831,9671,[7098981083]⟩, ⟨15955,35837,43349,[7135633163]⟩, ⟨15955,35843,16043,[7, 10301, 99469]⟩, ⟨15955,35849,569,[103, 69993353]⟩, ⟨15955,35855,41711,[12809, 565723]⟩, ⟨15955,35861,41789,[971, 7501033]⟩, ⟨15955,35867,11795,[151, 349, 138917]⟩, ⟨15955,35873,30689,[7358197943]⟩, ⟨15955,35879,41879,[11, 229, 2935981]⟩, ⟨15955,35885,9125,[7, 19, 37, 43, 35129]⟩, ⟨15955,35891,20219,[7471195103]⟩],
  [⟨15955,35897,25097,[13, 2777, 208003]⟩, ⟨15955,35903,25535,[53, 7753, 18367]⟩, ⟨15955,35909,9869,[7585343219]⟩, ⟨15955,35915,7523,[7623649367]⟩, ⟨15955,35921,48305,[17, 2347, 192037]⟩, ⟨65107,134231,106343,[7, 251, 431, 10169]⟩, ⟨65107,134237,10229,[149, 51941887]⟩, ⟨65107,134243,185675,[2351, 3308449]⟩, ⟨65107,134249,17369,[11, 710646877]⟩, ⟨65107,134255,53903,[7856197523]⟩, ⟨65107,134261,25565,[27919, 282797]⟩, ⟨65107,134267,127667,[23, 4273, 80737]⟩, ⟨65107,134273,144257,[7, 7, 29, 5611699]⟩, ⟨65107,134279,129335,[13, 18917, 32587]⟩, ⟨65107,134285,169541,[2459, 3275137]⟩, ⟨65107,134291,192923,[8093427263]⟩],
  [⟨65107,134297,100265,[8133423983]⟩, ⟨65107,134303,3935,[19, 19, 22641419]⟩, ⟨65107,134309,64301,[107, 76764601]⟩, ⟨65107,134315,101891,[7, 11, 47, 673, 3389]⟩, ⟨65107,134321,48209,[311, 26671153]⟩, ⟨65107,134327,37127,[17, 3907, 125497]⟩, ⟨65107,134333,20117,[1291, 6488129]⟩, ⟨65107,134339,66539,[8263, 1018649]⟩, ⟨65107,134345,52601,[157, 53873579]⟩, ⟨65107,134351,96815,[59, 281, 512657]⟩, ⟨65107,134357,52349,[7, 13, 211, 444803]⟩, ⟨65107,134363,3923,[659, 1051, 12391]⟩, ⟨65107,134369,79649,[29873, 288679]⟩, ⟨65107,134375,149207,[8665431563]⟩, ⟨65107,134381,78053,[11, 791571793]⟩, ⟨65107,134387,126011,[216037, 40499]⟩],
  [⟨65107,134393,193865,[283, 31065053]⟩, ⟨65107,134399,62207,[7, 239, 5280139]⟩, ⟨65107,134405,112589,[23, 385916101]⟩, ⟨65107,134411,153251,[37, 229, 643, 1637]⟩, ⟨65107,134417,164849,[19, 241, 1957037]⟩, ⟨65107,134423,195239,[73, 101, 1221223]⟩, ⟨65107,134429,73013,[17, 104369, 5099]⟩, ⟨65107,134435,101003,[13, 1979, 353329]⟩, ⟨65107,134441,57113,[7, 71, 18376879]⟩, ⟨65107,134447,22991,[11, 29, 43, 668999]⟩, ⟨65107,134453,171293,[9859, 935201]⟩, ⟨65107,134459,82931,[101, 107, 857201]⟩, ⟨65107,134465,33473,[811, 1231, 9323]⟩, ⟨65107,134471,101495,[977, 9571579]⟩, ⟨65107,134477,127877,[9395470043]⟩, ⟨65107,134483,114395,[7, 1348520777]⟩],
  [⟨65107,134489,158441,[26111, 363217]⟩, ⟨65107,134495,102047,[9528411203]⟩, ⟨65107,134501,154733,[9573002003]⟩, ⟨65107,134507,112451,[1201, 8008103]⟩, ⟨65107,134513,5009,[11, 13, 13, 607, 8563]⟩, ⟨65107,134519,187463,[9707608667]⟩, ⟨65107,134525,168917,[7, 53, 26287753]⟩, ⟨65107,134531,92459,[17, 19, 3049, 9949]⟩, ⟨65107,134537,30905,[311, 4049, 7817]⟩, ⟨65107,134543,29039,[23, 197, 2182529]⟩, ⟨65107,134549,185789,[107441, 92467]⟩, ⟨65107,134555,168083,[229, 43583387]⟩, ⟨65107,134561,5729,[499, 20093357]⟩, ⟨65107,134567,182807,[7, 7, 205565627]⟩, ⟨65107,134573,122405,[83, 827, 147419]⟩, ⟨65107,134579,158075,[11, 401, 431, 5347]⟩],
  [⟨65107,134585,190601,[1783, 5727401]⟩, ⟨65107,134591,123455,[13, 789127151]⟩, ⟨65107,134597,190733,[47, 1471, 149059]⟩, ⟨65107,134603,176099,[10352473559]⟩, ⟨65107,134609,158513,[7, 107, 13884643]⟩, ⟨65107,134615,13799,[10446864443]⟩, ⟨65107,134621,111221,[29, 8123, 44549]⟩, ⟨65107,134627,40907,[1597, 6601019]⟩, ⟨65107,134633,170585,[17, 17, 37, 990323]⟩, ⟨65107,134639,114959,[769, 1103, 12541]⟩, ⟨65107,134645,95837,[11, 19, 1777, 28771]⟩, ⟨65107,134651,62771,[7, 251, 6108979]⟩, ⟨65107,134657,193025,[337, 31993319]⟩, ⟨65107,134663,196535,[883, 3323, 3691]⟩, ⟨65107,134669,61637,[13, 317, 2639827]⟩, ⟨65107,134675,60443,[277, 39449219]⟩],
  [⟨65107,134681,93737,[23, 503, 948767]⟩, ⟨65107,134687,126431,[11025282563]⟩, ⟨65107,134693,23981,[7, 9883, 160079]⟩, ⟨65107,134699,147587,[1741, 6389267]⟩, ⟨65107,134705,35537,[43, 59, 4404079]⟩, ⟨65107,134711,67463,[11, 9721, 104953]⟩, ⟨65107,134717,96533,[63647, 177109]⟩, ⟨65107,134723,142955,[11322330479]⟩, ⟨65107,134729,82937,[1381, 8234867]⟩, ⟨65107,134735,84143,[7, 17, 95987557]⟩, ⟨196179,724565,98045,[1109, 10345207]⟩, ⟨196179,724571,750035,[13, 199, 641, 6949]⟩, ⟨196179,724577,398753,[101377, 114167]⟩, ⟨196179,724583,142679,[19, 503, 1216351]⟩, ⟨196179,724589,732005,[941, 12407623]⟩, ⟨196179,724595,214715,[103, 6101, 18661]⟩],
  [⟨196179,724601,654281,[7, 11, 152958859]⟩, ⟨196179,724607,700799,[11829184739]⟩, ⟨196179,724613,47693,[11880686387]⟩, ⟨196179,724619,420131,[29, 411459907]⟩, ⟨196179,724625,422513,[127, 94363289]⟩, ⟨196179,724631,348455,[2311, 5208173]⟩, ⟨196179,724637,518069,[12088187819]⟩, ⟨196179,724643,595211,[7, 23, 75406447]⟩, ⟨196179,724649,357785,[13, 937910651]⟩, ⟨196179,724655,723023,[12245389523]⟩, ⟨196179,724661,389021,[17, 723417139]⟩, ⟨196179,724667,263795,[11, 11, 53, 251, 7673]⟩, ⟨196179,724673,426305,[12403948247]⟩, ⟨196179,724679,217847,[37, 336678479]⟩, ⟨196179,724685,757253,[7, 7, 7, 73, 499637]⟩, ⟨196179,724691,31067,[71, 137, 349, 3701]⟩],
  [⟨196179,724697,692585,[19, 664077941]⟩, ⟨196179,724703,273695,[47, 419, 643439]⟩, ⟨196179,724709,65261,[12725160083]⟩, ⟨196179,724715,10691,[12779228663]⟩, ⟨196179,724721,533009,[45121, 284423]⟩, ⟨196179,724727,660167,[7, 13, 141624449]⟩, ⟨196179,724733,392789,[11, 233, 5049689]⟩, ⟨196179,724739,611243,[12997034543]⟩, ⟨196179,724745,208697,[13051869983]⟩, ⟨196179,724751,262127,[5417, 2419579]⟩, ⟨196179,724757,378941,[173, 4451, 17093]⟩, ⟨196179,724763,176915,[17, 8893, 87427]⟩, ⟨196179,724769,79073,[7, 1896107729]⟩, ⟨196179,724775,225431,[107, 124564129]⟩, ⟨196179,724781,727205,[23, 581918461]⟩, ⟨196179,724787,492539,[43, 312559133]⟩],
  [⟨196179,724793,601865,[29, 631, 737533]⟩, ⟨196179,724799,24767,[11, 1867, 659899]⟩, ⟨196179,724805,273293,[13, 1046825471]⟩, ⟨196179,724811,492131,[7, 19, 3677, 27943]⟩, ⟨196179,724817,760241,[9067, 1513397]⟩, ⟨196179,724823,609383,[353, 1399, 27901]⟩, ⟨196179,724829,703733,[128201, 107923]⟩, ⟨196179,724835,191051,[90371, 153733]⟩, ⟨196179,724841,422105,[5503, 2535041]⟩, ⟨196179,724847,470927,[317, 44188687]⟩, ⟨196179,724853,264413,[7, 101, 19894561]⟩, ⟨196179,724859,686003,[14123253383]⟩, ⟨196179,724865,340097,[11, 17, 709, 106961]⟩, ⟨196179,724871,362039,[15331, 928793]⟩, ⟨196179,724877,52037,[45751, 312509]⟩, ⟨196179,724883,222875,[13, 59, 1069, 17509]⟩],
  [⟨196179,724889,578729,[101, 181, 389, 2027]⟩, ⟨196179,724895,150623,[7, 83, 5419, 4597]⟩, ⟨196179,724901,81965,[37, 151, 2601089]⟩, ⟨196179,724907,488195,[197, 74067787]⟩, ⟨196179,724913,514385,[25747, 569021]⟩, ⟨196179,724919,392711,[23, 639564061]⟩, ⟨196179,724925,74645,[19, 107, 2221, 3271]⟩, ⟨196179,724931,317675,[11, 197, 449, 15241]⟩, ⟨196179,724937,408185,[7, 2267, 938251]⟩, ⟨196179,724943,759599,[641, 2819, 8273]⟩, ⟨196179,724949,242045,[15009330563]⟩, ⟨196179,724955,414803,[149, 101138827]⟩, ⟨196179,724961,619553,[13, 1163861651]⟩, ⟨196179,724967,37847,[17, 29, 269, 114547]⟩, ⟨196179,724973,501221,[15251719547]⟩, ⟨196179,724979,205115,[7, 7, 312504527]⟩],
  [⟨196179,724985,33353,[47, 53, 6171773]⟩, ⟨196179,724991,61439,[293, 52679911]⟩, ⟨196179,724997,474317,[11, 1408791289]⟩, ⟨196179,725003,195491,[607, 25631561]⟩, ⟨196179,725009,778481,[1301, 12006283]⟩, ⟨196179,725015,206759,[487, 32201549]⟩, ⟨196179,725021,274997,[7, 2249185469]⟩, ⟨196179,725027,401291,[631, 25050089]⟩, ⟨196179,725033,363545,[277, 57289091]⟩, ⟨196179,725039,538319,[13, 19, 64500869]⟩, ⟨196179,725045,508445,[43, 4973, 74797]⟩, ⟨196179,725051,346355,[16057481543]⟩, ⟨196179,725057,327617,[23, 317, 2211029]⟩, ⟨196179,725063,235895,[7, 11, 210180631]⟩, ⟨196179,725069,698501,[17, 313, 3053443]⟩, ⟨196179,725075,635867,[107, 152439229]⟩],
  [⟨982611,3084377,3094505,[186037, 88019]⟩, ⟨982611,3084383,1526687,[307, 53546417]⟩, ⟨982611,3084389,2433389,[359, 577, 79669]⟩, ⟨982611,3084395,597059,[16567167863]⟩, ⟨982611,3084401,1749137,[7, 12251, 193939]⟩, ⟨982611,3084407,248135,[157, 106345559]⟩, ⟨982611,3084413,3074261,[13, 71, 18159313]⟩, ⟨982611,3084419,2997803,[37, 73, 6229547]⟩, ⟨982611,3084425,2057657,[11, 8741, 175673]⟩, ⟨982611,3084431,3695,[1300639, 13037]⟩, ⟨982611,3084437,1260221,[29, 5323, 110269]⟩, ⟨982611,3084443,2250131,[7, 2441075297]⟩, ⟨982611,3084449,447329,[19, 902806733]⟩, ⟨982611,3084455,366359,[39047, 440989]⟩, ⟨982611,3084461,2413349,[24841, 695843]⟩, ⟨982611,3084467,1711739,[17, 1020690799]⟩],
  [⟨982611,3084473,521609,[401, 43436959]⟩, ⟨982611,3084479,810815,[17484867107]⟩, ⟨982611,3084485,2223629,[7, 2507383349]⟩, ⟨982611,3084491,316643,[11, 13, 23, 5356847]⟩, ⟨982611,3084497,1263665,[17685826343]⟩, ⟨982611,3084503,1499879,[17753153339]⟩, ⟨982611,3084509,18293,[103, 10739, 16111]⟩, ⟨982611,3084515,2798795,[5419, 3301037]⟩, ⟨982611,3084521,968537,[17956159103]⟩, ⟨982611,3084527,925199,[7, 2574881429]⟩, ⟨982611,3084533,2693981,[59, 353, 868697]⟩, ⟨982611,3084539,1604147,[18160706567]⟩, ⟨982611,3084545,1175297,[18229232663]⟩, ⟨982611,3084551,2985143,[18297930923]⟩, ⟨982611,3084557,337349,[11, 37061, 45053]⟩, ⟨982611,3084563,2842907,[19, 47, 1483, 13921]⟩],
  [⟨982611,3084569,1162025,[7, 7, 13, 17, 691, 2473]⟩, ⟨982611,3084575,2042591,[18574449923]⟩, ⟨982611,3084581,1614509,[3259, 5720777]⟩, ⟨982611,3084587,1910147,[18713748023]⟩, ⟨982611,3084593,1877969,[249097, 75407]⟩, ⟨982611,3084599,2585735,[43, 43, 53, 192391]⟩, ⟨982611,3084605,3100181,[126839, 149197]⟩, ⟨982611,3084611,875,[7, 29, 93568621]⟩, ⟨982611,3084617,438521,[541, 35240363]⟩, ⟨982611,3084623,1140143,[11, 1889, 920921]⟩, ⟨982611,3084629,2647037,[23, 835077109]⟩, ⟨982611,3084635,1750739,[457, 42183599]⟩, ⟨982611,3084641,348833,[37, 522951659]⟩, ⟨982611,3084647,2783831,[13, 13, 114915347]⟩, ⟨982611,3084653,172133,[7, 7583, 367219]⟩, ⟨982611,3084659,293819,[19564185887]⟩],
  [⟨982611,3084665,2853065,[19636196303]⟩, ⟨982611,3084671,3059327,[17, 1159316659]⟩, ⟨982611,3084677,1589069,[19, 229, 4546253]⟩, ⟨982611,3084683,69155,[127, 156325097]⟩, ⟨982611,3084689,1429361,[11, 11, 83, 1984069]⟩, ⟨982611,3084695,1343015,[7, 1637, 1745257]⟩, ⟨982611,3084701,720053,[1621, 12382463]⟩, ⟨982611,3084707,1878539,[929, 1289, 16823]⟩, ⟨982611,3084713,1450649,[107, 271, 697267]⟩, ⟨982611,3084719,1631567,[20292257747]⟩, ⟨982611,3084725,2102429,[13, 1566618671]⟩, ⟨982611,3084731,527219,[258967, 78929]⟩, ⟨982611,3084737,2096705,[7, 277, 431, 24547]⟩, ⟨982611,3084743,745463,[211, 97575689]⟩, ⟨982611,3084749,2900741,[379, 54519713]⟩, ⟨982611,3084755,1338971,[11, 101, 18665753]⟩],
  [⟨982611,3084761,286313,[68639, 303217]⟩, ⟨982611,3084767,1698335,[23, 12853, 70657]⟩, ⟨982611,3084773,3130349,[17, 1747, 705841]⟩, ⟨982611,3084779,2068163,[7, 3005453201]⟩, ⟨982611,3084785,900881,[29, 728060467]⟩, ⟨982611,3084791,1900487,[19, 101, 11041957]⟩, ⟨982611,3084797,152405,[16699, 1273457]⟩, ⟨982611,3084803,3123371,[13, 1641660203]⟩, ⟨982611,3084809,1842233,[137, 347, 450533]⟩, ⟨982611,3084815,236783,[4483, 4794641]⟩, ⟨982611,3084821,2043197,[7, 11, 823, 340393]⟩, ⟨982611,3084827,2062355,[587, 36878869]⟩, ⟨982611,3084833,1110497,[21724929719]⟩, ⟨982611,3084839,998807,[71, 307072477]⟩, ⟨982611,3084845,69029,[47, 197, 569, 4153]⟩, ⟨982611,3084851,669947,[21957126623]⟩],
  [⟨982611,3084857,736265,[43, 73, 251, 27967]⟩, ⟨982611,3084863,2088383,[7, 7, 37, 107, 113989]⟩, ⟨982611,3084869,929933,[22190972147]⟩, ⟨982611,3084875,2598755,[17, 2237, 585587]⟩, ⟨982611,3084881,1275569,[13, 587, 2928553]⟩, ⟨2031187,6230615,8386919,[11, 59, 34555427]⟩, ⟨2031187,6230621,8671733,[22505340779]⟩, ⟨2031187,6230627,11009867,[22584394127]⟩, ⟨2031187,6230633,8887769,[7, 19, 23, 229, 32353]⟩, ⟨2031187,6230639,7376015,[967, 23519189]⟩, ⟨2031187,6230645,6598109,[53, 16349, 26339]⟩, ⟨2031187,6230651,7339187,[349, 65623091]⟩, ⟨2031187,6230657,1518977,[22982438807]⟩, ⟨2031187,6230663,7672631,[403849, 57107]⟩, ⟨2031187,6230669,2097221,[311, 74414653]⟩, ⟨2031187,6230675,8706971,[7, 829, 1231, 3251]⟩],
  [⟨2031187,6230681,11477417,[11, 239, 8864291]⟩, ⟨2031187,6230687,2066783,[13, 29, 383, 161957]⟩, ⟨2031187,6230693,5408045,[23466232403]⟩, ⟨2031187,6230699,2643971,[23547518903]⟩, ⟨2031187,6230705,390737,[17, 1389940759]⟩, ⟨2031187,6230711,9202439,[241, 4091, 24049]⟩, ⟨2031187,6230717,8386709,[7, 186049, 18269]⟩, ⟨2031187,6230723,4500971,[48073, 496631]⟩, ⟨2031187,6230729,1550201,[23956768223]⟩, ⟨2031187,6230735,5157935,[3967, 6059789]⟩, ⟨2031187,6230741,10458749,[107, 1789, 126013]⟩, ⟨2031187,6230747,7903571,[11, 19, 115811383]⟩, ⟨2031187,6230753,1159457,[1319, 18413617]⟩, ⟨2031187,6230759,6021335,[7, 3481533149]⟩, ⟨2031187,6230765,6822629,[13, 2593, 725447]⟩, ⟨2031187,6230771,10704443,[23, 179999, 5927]⟩],
  [⟨2031187,6230777,8326985,[229, 107516963]⟩, ⟨2031187,6230783,12053759,[619, 39911657]⟩, ⟨2031187,6230789,1819085,[199, 461, 270217]⟩, ⟨2031187,6230795,3186851,[19949, 1246867]⟩, ⟨2031187,6230801,11812337,[7, 3533, 1009189]⟩, ⟨2031187,6230807,2184359,[17, 1831, 804541]⟩, ⟨2031187,6230813,9717557,[11, 37, 1447, 42667]⟩, ⟨2031187,6230819,6599819,[173, 145739371]⟩, ⟨2031187,6230825,12269849,[25298180543]⟩, ⟨2031187,6230831,4002767,[151, 168103589]⟩, ⟨2031187,6230837,5170973,[353, 8243, 8753]⟩, ⟨2031187,6230843,11030003,[7, 13, 43, 6530831]⟩, ⟨2031187,6230849,4160705,[25641180503]⟩, ⟨2031187,6230855,173687,[47, 103, 811, 6553]⟩, ⟨2031187,6230861,12082565,[19, 29, 1433, 32693]⟩, ⟨2031187,6230867,1353947,[25900455167]⟩],
  [⟨2031187,6230873,7996649,[149, 174411187]⟩, ⟨2031187,6230879,11012255,[11, 401, 5911193]⟩, ⟨2031187,6230885,3729005,[7, 7, 281, 443, 4289]⟩, ⟨2031187,6230891,8356163,[26248865399]⟩, ⟨2031187,6230897,1920401,[26336453447]⟩, ⟨2031187,6230903,898631,[2351, 11239573]⟩, ⟨2031187,6230909,4210133,[17, 23, 67806173]⟩, ⟨2031187,6230915,8852267,[83, 947, 338423]⟩, ⟨2031187,6230921,4281017,[13, 2052981083]⟩, ⟨2031187,6230927,11185007,[7, 8263, 462947]⟩, ⟨2031187,6230933,1155005,[26866076483]⟩, ⟨2031187,6230939,1972883,[283, 421, 226241]⟩, ⟨2031187,6230945,5214305,[11, 2458562053]⟩, ⟨2031187,6230951,3695639,[65147, 416497]⟩, ⟨2031187,6230957,9422885,[37831, 719597]⟩, ⟨2031187,6230963,9950075,[53, 463, 727, 1531]⟩],
  [⟨2031187,6230969,11469449,[7, 59, 66350491]⟩, ⟨2031187,6230975,6216767,[19, 1446994097]⟩, ⟨2031187,6230981,8975117,[6353, 4341763]⟩, ⟨2031187,6230987,3406307,[1103, 25089529]⟩, ⟨2031187,6230993,3155249,[71, 19219, 20347]⟩, ⟨2031187,6230999,6328295,[13, 181, 2473, 4787]⟩, ⟨2031187,6231005,8576117,[251, 111340753]⟩, ⟨2031187,6231011,2804171,[7, 11, 17, 21419291]⟩, ⟨2031187,6231017,3732569,[20981, 1340707]⟩, ⟨2031187,6231023,8813327,[73, 386590331]⟩, ⟨2031187,6231029,8831069,[49801, 568523]⟩, ⟨2031187,6231035,3735347,[29, 37, 311, 85121]⟩, ⟨2031187,6231041,11594753,[46327, 615137]⟩, ⟨2031187,6231047,4987319,[23, 186671, 6659]⟩, ⟨2031187,6231053,2972357,[7, 3119, 1313731]⟩, ⟨2031187,6231059,2872859,[779341, 36923]⟩],
  [⟨2031187,6231065,7145513,[373, 77396051]⟩, ⟨2031187,6231071,4941791,[919, 31514741]⟩, ⟨2031187,6231077,2811821,[11, 13, 157, 1294177]⟩, ⟨2031187,6231083,11340419,[107, 272423269]⟩, ⟨2031187,6231089,10208465,[19, 101, 15238777]⟩, ⟨2031187,6231095,6873479,[7, 881, 937, 5077]⟩, ⟨2031187,6231101,1778453,[43, 1511, 452983]⟩, ⟨2031187,6231107,5167211,[5743, 5141249]⟩, ⟨2031187,6231113,11607545,[17, 197, 349, 25343]⟩, ⟨2031187,6231119,4162223,[29715856883]⟩, ⟨10419795,43979861,13453565,[101, 295158343]⟩, ⟨10419795,43979867,39320531,[55793, 536023]⟩, ⟨10419795,43979873,30576545,[7, 47, 197, 462899]⟩, ⟨10419795,43979879,30197591,[11, 11, 248740643]⟩, ⟨10419795,43979885,47191397,[59617, 506459]⟩, ⟨10419795,43979891,34582715,[13, 233, 9999907]⟩],
  [⟨10419795,43979897,33756617,[30386074319]⟩, ⟨10419795,43979903,27044735,[185369, 164443]⟩, ⟨10419795,43979909,33408077,[127, 240782669]⟩, ⟨10419795,43979915,17412899,[7, 7, 626048327]⟩, ⟨10419795,43979921,30354545,[23, 23, 277, 210011]⟩, ⟨10419795,43979927,41265959,[4903, 6296333]⟩, ⟨10419795,43979933,38277557,[251, 967, 127591]⟩, ⟨10419795,43979939,32653067,[19, 1635068117]⟩, ⟨10419795,43979945,41471897,[11, 29, 1061, 92077]⟩, ⟨10419795,43979951,42254927,[17, 17, 108174707]⟩, ⟨10419795,43979957,276893,[7, 4480128197]⟩, ⟨10419795,43979963,31068275,[31459510727]⟩, ⟨10419795,43979969,6519617,[13, 107, 1447, 15679]⟩, ⟨10419795,43979975,4812023,[23159, 1366957]⟩, ⟨10419795,43979981,45545477,[31756590683]⟩, ⟨10419795,43979987,21128027,[311, 877, 116797]⟩],
  [⟨10419795,43979993,4205417,[37, 863667011]⟩, ⟨10419795,43979999,29468447,[7, 4579362149]⟩, ⟨10419795,43980005,35686637,[32155598483]⟩, ⟨10419795,43980011,32043971,[11, 9433, 310861]⟩, ⟨10419795,43980017,7953425,[53, 610497163]⟩, ⟨10419795,43980023,22408391,[1277, 1367, 18593]⟩, ⟨10419795,43980029,8955989,[32557934603]⟩, ⟨10419795,43980035,39058859,[1871, 17455393]⟩, ⟨10419795,43980041,31394105,[7, 38449, 121721]⟩, ⟨10419795,43980047,42285551,[13, 66851, 37813]⟩, ⟨10419795,43980053,4887101,[17, 19, 19, 5371291]⟩, ⟨10419795,43980059,1981715,[23, 59, 467, 52177]⟩, ⟨10419795,43980065,9613025,[53267, 622669]⟩, ⟨10419795,43980071,5311127,[33270073163]⟩, ⟨10419795,43980077,27329189,[11, 3169, 957361]⟩, ⟨10419795,43980083,16969211,[7, 4782204521]⟩],
  [⟨10419795,43980089,20138249,[2711, 3041, 4073]⟩, ⟨10419795,43980095,6904511,[43, 137, 2131, 2683]⟩, ⟨10419795,43980101,45233549,[33785051123]⟩, ⟨10419795,43980107,27905123,[1171, 28939949]⟩, ⟨10419795,43980113,38359985,[33992521127]⟩, ⟨10419795,43980119,1615463,[29, 107, 1579, 6959]⟩, ⟨10419795,43980125,31188725,[7, 13, 13, 28910261]⟩, ⟨10419795,43980131,3347531,[70657, 485519]⟩, ⟨10419795,43980137,32688857,[34410005759]⟩, ⟨10419795,43980143,49277327,[11, 3137718937]⟩, ⟨10419795,43980149,37704413,[83, 6551, 63671]⟩, ⟨10419795,43980155,25395635,[17, 47, 71, 317, 1931]⟩, ⟨10419795,43980161,47131265,[15199, 2291657]⟩, ⟨10419795,43980167,20095031,[7, 19, 262681583]⟩, ⟨10419795,43980173,9254213,[35042620187]⟩, ⟨10419795,43980179,38817947,[113591, 309433]⟩],
  [⟨10419795,43980185,19623593,[439, 80307977]⟩, ⟨10419795,43980191,16959071,[35361814403]⟩, ⟨10419795,43980197,34720301,[23, 73, 1459, 14479]⟩, ⟨10419795,43980203,15416579,[13, 2736591059]⟩, ⟨10419795,43980209,40768337,[7, 7, 11, 103, 642739]⟩, ⟨10419795,43980215,5036039,[37, 967308479]⟩, ⟨10419795,43980221,33607061,[2731, 13144673]⟩, ⟨10419795,43980227,30311147,[286073, 125863]⟩, ⟨10419795,43980233,46339193,[36114126047]⟩, ⟨10419795,43980239,7590191,[13831, 2618933]⟩, ⟨10419795,43980245,33651581,[47977, 757259]⟩, ⟨10419795,43980251,48815699,[7, 2753, 1890913]⟩, ⟨10419795,43980257,519713,[17, 2149927687]⟩, ⟨10419795,43980263,12398039,[337, 108777371]⟩, ⟨10419795,43980269,33198053,[9679, 3798677]⟩, ⟨10419795,43980275,27888443,[11, 35279, 95027]⟩],
  [⟨10419795,43980281,16227401,[13, 19, 4327, 34607]⟩, ⟨10419795,43980287,41740799,[1171, 31679729]⟩, ⟨10419795,43980293,1984205,[7, 29, 2887, 63487]⟩, ⟨10419795,43980299,30164387,[701, 1543, 34501]⟩, ⟨10419795,43980305,9870065,[37428494183]⟩, ⟨10419795,43980311,33653159,[433, 86696171]⟩, ⟨10419795,43980317,20339765,[881, 42736219]⟩, ⟨10419795,43980323,48581003,[3701, 10203187]⟩, ⟨10419795,43980329,48162329,[37873600703]⟩, ⟨10419795,43980335,37744847,[7, 23, 53, 4451591]⟩, ⟨10419795,43980341,3148829,[11, 269, 3449, 3733]⟩, ⟨10419795,43980347,44913395,[727, 52558097]⟩, ⟨10419795,43980353,28047809,[43, 1277, 697897]⟩, ⟨10419795,43980359,20951927,[13, 17, 173913703]⟩, ⟨10419795,43980365,15209093,[2927, 13169749]⟩, ⟨10419795,43980371,892379,[155003, 249421]⟩],
  [⟨27197011,94312025,99013097,[7, 5539196057]⟩, ⟨27197011,94312031,138855839,[839, 46350373]⟩, ⟨27197011,94312037,171354989,[641, 60845203]⟩, ⟨27197011,94312043,132900419,[19, 2058726797]⟩, ⟨27197011,94312049,116517521,[431, 91021033]⟩, ⟨27197011,94312055,12952391,[11, 10433, 342833]⟩, ⟨27197011,94312061,20681429,[59, 668800753]⟩, ⟨27197011,94312067,11954219,[7, 7583, 745543]⟩, ⟨27197011,94312073,39141305,[883, 44948261]⟩, ⟨27197011,94312079,33769583,[101, 394105783]⟩, ⟨27197011,94312085,32113853,[13, 37, 47, 47, 37571]⟩, ⟨27197011,94312091,61857683,[40036093607]⟩, ⟨27197011,94312097,111824225,[811, 9461, 5233]⟩, ⟨27197011,94312103,8990999,[277, 145373279]⟩, ⟨27197011,94312109,97828133,[7, 17, 107, 3171671]⟩, ⟨27197011,94312115,100370555,[29, 101, 3617, 3823]⟩],
  [⟨27197011,94312121,130551689,[11, 23, 151, 211, 5039]⟩, ⟨27197011,94312127,38754623,[4621, 8815343]⟩, ⟨27197011,94312133,188348429,[8699, 4696297]⟩, ⟨27197011,94312139,107552483,[197, 1237, 168127]⟩, ⟨27197011,94312145,103744049,[21269, 1931851]⟩, ⟨27197011,94312151,94911719,[7, 7, 7, 7, 149, 115183]⟩, ⟨27197011,94312157,189755765,[19, 293, 317, 23417]⟩, ⟨27197011,94312163,50388683,[13, 229, 797, 17467]⟩, ⟨27197011,94312169,196419929,[41562152063]⟩, ⟨27197011,94312175,15521807,[2281, 18273179]⟩, ⟨27197011,94312181,80635229,[41800317347]⟩, ⟨27197011,94312187,172983347,[11, 3810885493]⟩, ⟨27197011,94312193,57796865,[7, 349, 17208101]⟩, ⟨27197011,94312199,15247031,[27827, 1515049]⟩, ⟨27197011,94312205,146771909,[42279373979]⟩, ⟨27197011,94312211,41044763,[17, 14897, 167423]⟩],
  [⟨27197011,94312217,48911657,[401, 106035583]⟩, ⟨27197011,94312223,369887,[42641058563]⟩, ⟨27197011,94312229,126299309,[71, 521, 1156013]⟩, ⟨27197011,94312235,65204099,[7, 6126189137]⟩, ⟨27197011,94312241,41738705,[13, 173, 19121743]⟩, ⟨27197011,94312247,3690119,[1667, 1789, 14461]⟩, ⟨27197011,94312253,3209237,[11, 11, 11, 3049, 10657]⟩, ⟨27197011,94312259,168013163,[23, 43, 107, 409841]⟩, ⟨27197011,94312265,118328057,[43492998239]⟩, ⟨27197011,94312271,28024751,[19, 49667, 46219]⟩, ⟨27197011,94312277,133967357,[7, 593, 10536853]⟩, ⟨27197011,94312283,124469459,[73, 3637, 165203]⟩, ⟨27197011,94312289,49400993,[29, 23041, 65827]⟩, ⟨27197011,94312295,2954327,[83, 531426793]⟩, ⟨27197011,94312301,2591333,[53, 5987, 139397]⟩, ⟨27197011,94312307,66119099,[37, 503, 2383333]⟩],
  [⟨27197011,94312313,68985545,[17, 232103, 11273]⟩, ⟨27197011,94312319,156805247,[7, 11, 13, 127, 350869]⟩, ⟨27197011,94312325,134039885,[44729627699]⟩, ⟨27197011,94312331,41441315,[1321, 33955007]⟩, ⟨27197011,94312337,25856369,[307, 146513789]⟩, ⟨27197011,94312343,92592167,[63841, 706523]⟩, ⟨27197011,94312349,18818741,[353, 128132491]⟩, ⟨27197011,94312355,142464011,[313, 144909383]⟩, ⟨27197011,94312361,32341145,[7, 1721, 3775441]⟩, ⟨27197011,94312367,91135823,[47, 199, 317, 15383]⟩, ⟨27197011,94312373,1203869,[45735640163]⟩, ⟨27197011,94312379,90314099,[809, 56690287]⟩, ⟨27197011,94312385,93911105,[11, 19, 2269, 96979]⟩, ⟨27197011,94312391,111507959,[229, 201383183]⟩, ⟨27197011,94312397,185314565,[13, 23, 431, 358847]⟩, ⟨27197011,94312403,192305243,[7, 157, 709, 59513]⟩],
  [⟨27197011,94312409,28178537,[107, 434579149]⟩, ⟨27197011,94312415,12018719,[17, 59, 9623, 4831]⟩, ⟨27197011,94312421,83578349,[74903, 624229]⟩, ⟨27197011,94312427,147347651,[46885306103]⟩, ⟨27197011,94312433,176617745,[883, 53243741]⟩, ⟨27197011,94312439,85776839,[2333, 20207191]⟩, ⟨27197011,94312445,114883925,[7, 7, 138157, 6983]⟩, ⟨27197011,94312451,28201643,[11, 271, 3167, 5021]⟩, ⟨27197011,94312457,191100473,[727, 4253, 15373]⟩, ⟨27197011,94312463,199546607,[29, 49697, 33071]⟩, ⟨27197011,94312469,19920701,[181, 264048023]⟩, ⟨27197011,94312475,118686227,[13, 103, 251, 142591]⟩, ⟨27197011,94312481,22440929,[3209, 14974783]⟩, ⟨27197011,94312487,52483991,[7, 6883589789]⟩, ⟨27197011,94312493,132839333,[1153219, 41897]⟩, ⟨27197011,94312499,109159163,[19, 239, 10669003]⟩],
  [⟨27197011,94312505,191714825,[48579707279]⟩, ⟨27197011,94312511,51435455,[277, 175854551]⟩, ⟨27197011,94312517,174078605,[11, 17, 43, 6074363]⟩, ⟨27197011,94312523,166850915,[9697, 5050679]⟩, ⟨27197011,94312529,35729585,[7, 37, 189610637]⟩, ⟨228523603,496965719,84890471,[23, 229, 9349177]⟩, ⟨228523603,496965725,698186741,[241, 204876827]⟩, ⟨228523603,496965731,760490315,[49508755343]⟩, ⟨228523603,496965737,469759961,[13, 3818648891]⟩, ⟨228523603,496965743,524109455,[7741, 6430223]⟩, ⟨228523603,496965749,250869725,[137, 364310347]⟩, ⟨228523603,496965755,131925683,[7, 7149274241]⟩, ⟨228523603,496965761,295249793,[50179562903]⟩, ⟨228523603,496965767,317599031,[11, 3307, 1383139]⟩, ⟨228523603,496965773,415525445,[8693, 5803471]⟩, ⟨228523603,496965779,185714075,[827, 2657, 23021]⟩],
  [⟨228523603,496965785,246004649,[50720550767]⟩, ⟨228523603,496965791,533988191,[50856402563]⟩, ⟨228523603,496965797,730533677,[7, 19, 4409, 86959]⟩, ⟨228523603,496965803,160702979,[17, 53, 56746763]⟩, ⟨228523603,496965809,780677201,[419, 12161, 10061]⟩, ⟨228523603,496965815,166413575,[13, 389, 10164571]⟩, ⟨228523603,496965821,288072341,[29, 24223, 73369]⟩, ⟨228523603,496965827,330192875,[607, 85134449]⟩, ⟨228523603,496965833,164659577,[11, 47, 100220819]⟩, ⟨228523603,496965839,405204527,[7, 71, 359, 291173]⟩, ⟨228523603,496965845,276652157,[52090001027]⟩, ⟨228523603,496965851,530522963,[52228286183]⟩, ⟨228523603,496965857,793783073,[23, 709, 3211309]⟩, ⟨228523603,496965863,568097495,[197, 266525839]⟩, ⟨228523603,496965869,320275685,[101, 4157, 125387]⟩, ⟨228523603,496965875,665174075,[911371, 57917]⟩],
  [⟨228523603,496965881,305277257,[7, 7560483449]⟩, ⟨228523603,496965887,686810879,[197, 269356039]⟩, ⟨228523603,496965893,391826381,[13, 4092549311]⟩, ⟨228523603,496965899,466479779,[11, 587, 8261327]⟩, ⟨228523603,496965905,191559665,[17, 73, 101, 426707]⟩, ⟨228523603,496965911,784314023,[19, 2822348537]⟩, ⟨228523603,496965917,750940469,[253321, 212243]⟩, ⟨228523603,496965923,628874891,[7, 7, 5119, 214913]⟩, ⟨228523603,496965929,207917849,[18749, 2882731]⟩, ⟨228523603,496965935,567332303,[37, 107, 997, 13729]⟩, ⟨228523603,496965941,409678109,[2621, 20729503]⟩, ⟨228523603,496965947,179853299,[353, 631, 244561]⟩, ⟨228523603,496965953,15365825,[59, 1193, 775949]⟩, ⟨228523603,496965959,37404791,[43, 787, 1618139]⟩, ⟨228523603,496965965,266454917,[7, 11, 21937, 32503]⟩, ⟨228523603,496965971,255627995,[13, 13, 499, 652733]⟩],
  [⟨228523603,496965977,508927721,[83, 664928821]⟩, ⟨228523603,496965983,718504607,[55332806723]⟩, ⟨228523603,496965989,137261165,[55476770579]⟩, ⟨228523603,496965995,289295171,[23, 29, 9551, 8731]⟩, ⟨228523603,496966001,502826897,[10739, 5192797]⟩, ⟨228523603,496966007,756781127,[7, 17, 7237, 64921]⟩, ⟨228523603,496966013,656467925,[56055123083]⟩, ⟨228523603,496966019,805027115,[1153, 48742703]⟩, ⟨228523603,496966025,550186169,[19, 2965568453]⟩, ⟨228523603,496966031,501867887,[11, 28657, 179209]⟩, ⟨228523603,496966037,81553853,[2699, 20984617]⟩, ⟨228523603,496966043,436708499,[21101, 2691043]⟩, ⟨228523603,496966049,710347361,[7, 13, 625606229]⟩, ⟨228523603,496966055,551026199,[1231, 2473, 18749]⟩, ⟨228523603,496966061,195277349,[323443, 176921]⟩, ⟨228523603,496966067,559234427,[57371083103]⟩],
  [⟨228523603,496966073,14883977,[9859, 5834117]⟩, ⟨228523603,496966079,7198271,[251, 229746169]⟩, ⟨228523603,496966085,65338637,[107, 6577, 82153]⟩, ⟨228523603,496966091,319046627,[7, 39551, 209359]⟩, ⟨228523603,496966097,551542577,[11, 5282817493]⟩, ⟨228523603,496966103,286124519,[311, 701, 267233]⟩, ⟨228523603,496966109,713426549,[17, 3435807547]⟩, ⟨228523603,496966115,283964363,[47, 503, 2476967]⟩, ⟨228523603,496966121,563301977,[53, 233, 4754027]⟩, ⟨228523603,496966127,480326927,[13, 4527479711]⟩, ⟨228523603,496966133,259000925,[7, 23, 366504643]⟩, ⟨228523603,496966139,720111923,[19, 281, 11080261]⟩, ⟨228523603,496966145,419751425,[1361, 3557, 12251]⟩, ⟨228523603,496966151,84095927,[1483, 40093601]⟩, ⟨228523603,496966157,173786309,[37, 1611076799]⟩, ⟨228523603,496966163,636403739,[11, 11, 493893623]⟩],
  [⟨228523603,496966169,220832297,[29, 29, 1907, 37357]⟩, ⟨228523603,496966175,724427231,[7, 401, 21398101]⟩, ⟨228523603,496966181,601715117,[60216524243]⟩, ⟨228523603,496966187,515822723,[347, 10301, 16889]⟩, ⟨228523603,496966193,5242577,[503, 120320881]⟩, ⟨228523603,496966199,153467783,[60674227739]⟩, ⟨228523603,496966205,548457749,[13, 283, 16533653]⟩, ⟨228523603,496966211,378438251,[17, 151, 23755609]⟩, ⟨228523603,496966217,650901497,[7, 7, 43, 449, 64621]⟩, ⟨228523603,496966223,749059247,[61288098803]⟩, ⟨1033829971,2107578965,222630653,[11, 149, 761, 49261]⟩, ⟨1033829971,2107578971,927237587,[107, 4463, 128987]⟩, ⟨1033829971,2107578977,2749565345,[887, 69618049]⟩, ⟨1033829971,2107578983,2425053527,[7077409, 8747]⟩, ⟨1033829971,2107578989,2005466981,[19, 3266381177]⟩, ⟨1033829971,2107578995,2642942651,[7, 53269, 166853]⟩],
  [⟨1033829971,2107579001,1542991817,[71, 127, 6917191]⟩, ⟨1033829971,2107579007,1392682367,[23, 251, 701, 15451]⟩, ⟨1033829971,2107579013,1693896269,[103, 20773, 29297]⟩, ⟨1033829971,2107579019,915209507,[13, 4833912371]⟩, ⟨1033829971,2107579025,1777854065,[3767, 16723537]⟩, ⟨1033829971,2107579031,1718748455,[11, 5741320657]⟩, ⟨1033829971,2107579037,1121991605,[7, 3307, 2734967]⟩, ⟨1033829971,2107579043,262105355,[59, 1075749757]⟩, ⟨1033829971,2107579049,1443113369,[17, 349, 10724251]⟩, ⟨1033829971,2107579055,1529248847,[379, 3119, 53959]⟩, ⟨1033829971,2107579061,1593475997,[63943255907]⟩, ⟨1033829971,2107579067,3044022899,[3797, 16882219]⟩, ⟨1033829971,2107579073,459306305,[2707, 4339, 5471]⟩, ⟨1033829971,2107579079,1874822903,[7, 29, 73, 4347097]⟩, ⟨1033829971,2107579085,1982489093,[1024591, 63029]⟩, ⟨1033829971,2107579091,2971684187,[337949, 191563]⟩],
  [⟨1033829971,2107579097,194889065,[11, 13, 453834721]⟩, ⟨1033829971,2107579103,106635551,[19, 18049, 189713]⟩, ⟨1033829971,2107579109,2811237101,[65218835603]⟩, ⟨1033829971,2107579115,822984131,[37, 1767012587]⟩, ⟨1033829971,2107579121,1560712721,[7, 30529, 306689]⟩, ⟨1033829971,2107579127,2894186183,[65701516763]⟩, ⟨1033829971,2107579133,3117634133,[47, 1401339109]⟩, ⟨1033829971,2107579139,190752683,[66024623663]⟩, ⟨1033829971,2107579145,1380639545,[23, 2877677113]⟩, ⟨1033829971,2107579151,600994799,[17, 277, 3061, 4603]⟩, ⟨1033829971,2107579157,2695846973,[66511267523]⟩, ⟨1033829971,2107579163,2286798611,[7, 11, 52153, 16603]⟩, ⟨1033829971,2107579169,2842437857,[66837021623]⟩, ⟨1033829971,2107579175,2574165143,[13, 53, 97242811]⟩, ⟨1033829971,2107579181,2965302437,[1483, 45289169]⟩, ⟨1033829971,2107579187,2721470459,[31567, 2132849]⟩],
  [⟨1033829971,2107579193,1072259849,[67491717263]⟩, ⟨1033829971,2107579199,975590591,[173, 391075471]⟩, ⟨1033829971,2107579205,2944941965,[7, 311, 31153267]⟩, ⟨1033829971,2107579211,2841646691,[43, 83, 101, 188603]⟩, ⟨1033829971,2107579217,1512770993,[19, 3586877597]⟩, ⟨1033829971,2107579223,1365508199,[68316081083]⟩, ⟨1033829971,2107579229,2915635445,[11, 1031, 2203, 2741]⟩, ⟨1033829971,2107579235,3112910411,[68647697039]⟩, ⟨1033829971,2107579241,3157206233,[197, 197, 1773143]⟩, ⟨1033829971,2107579247,551068559,[7, 7, 101, 13938247]⟩, ⟨1033829971,2107579253,2583862493,[13, 17, 17, 29, 634651]⟩, ⟨1033829971,2107579259,792497075,[353, 4931, 39821]⟩, ⟨1033829971,2107579265,1098196097,[157, 487, 908741]⟩, ⟨1033829971,2107579271,1592244791,[69648980267]⟩, ⟨1033829971,2107579277,3108347717,[1872919, 37277]⟩, ⟨1033829971,2107579283,1254701723,[23, 2953, 1030417]⟩],
  [⟨1033829971,2107579289,1646921897,[7, 383, 773, 33851]⟩, ⟨1033829971,2107579295,1238581343,[11, 4079, 1567271]⟩, ⟨1033829971,2107579301,3023983661,[1069, 3613, 18251]⟩, ⟨1033829971,2107579307,790824707,[137, 211, 607, 4027]⟩, ⟨1033829971,2107579313,1402228049,[107, 967, 684547]⟩, ⟨1033829971,2107579319,1034400263,[70999104923]⟩, ⟨1033829971,2107579325,645953429,[1553, 45826843]⟩, ⟨1033829971,2107579331,1784949995,[7, 13, 19, 853, 48371]⟩, ⟨1033829971,2107579337,834662009,[37, 1619, 1193761]⟩, ⟨1033829971,2107579343,3135769391,[71680661363]⟩, ⟨1033829971,2107579349,2652063101,[7691, 9342313]⟩, ⟨1033829971,2107579355,1981507667,[17, 431, 431, 22807]⟩, ⟨1033829971,2107579361,543844385,[11, 6563152837]⟩, ⟨1033829971,2107579367,200918999,[72366565643]⟩, ⟨1033829971,2107579373,3107813861,[7, 153437, 67537]⟩, ⟨1033829971,2107579379,2639787323,[26029, 2793467]⟩],
  [⟨1033829971,2107579385,2435757641,[15541, 4689779]⟩, ⟨1033829971,2107579391,928048127,[11743, 6221309]⟩, ⟨1033829971,2107579397,277958861,[59, 9257, 134081]⟩, ⟨1033829971,2107579403,3061157795,[3916321, 18743]⟩, ⟨1033829971,2107579409,2633061617,[13, 457, 12384683]⟩, ⟨1033829971,2107579415,744217511,[7, 47, 224168611]⟩, ⟨1033829971,2107579421,2604172853,[23, 311, 643, 16073]⟩, ⟨1033829971,2107579427,514356107,[11, 29, 71, 3271687]⟩, ⟨1033829971,2107579433,1586249753,[12713, 5842471]⟩, ⟨1033829971,2107579439,422554319,[927397, 80279]⟩, ⟨1033829971,2107579445,998266397,[19, 743, 5286247]⟩, ⟨1033829971,2107579451,1699306739,[74801669447]⟩, ⟨1033829971,2107579457,2092626881,[7, 17, 229, 1129, 2437]⟩, ⟨1033829971,2107579463,1458818423,[107, 5441, 129089]⟩, ⟨1033829971,2107579469,564493445,[43, 659, 2658379]⟩, ⟨1033829971,2107579475,350324699,[181, 417167459]⟩],
  [⟨4255055443,8550030425,4584795113,[199, 751, 506423]⟩, ⟨4255055443,8550030431,10117595039,[13, 2477, 2355883]⟩, ⟨4255055443,8550030437,11590972781,[11, 53, 130427861]⟩, ⟨4255055443,8550030443,4428574787,[7, 1553, 7011073]⟩, ⟨4255055443,8550030449,2607883409,[673, 113514983]⟩, ⟨4255055443,8550030455,1527741767,[349, 219409943]⟩, ⟨4255055443,8550030461,2729458901,[73, 1051408691]⟩, ⟨4255055443,8550030467,12743807531,[269, 285992107]⟩, ⟨4255055443,8550030473,732109241,[77111197343]⟩, ⟨4255055443,8550030479,7807599215,[857, 2441, 36947]⟩, ⟨4255055443,8550030485,2892549821,[7, 7, 1447, 1092629]⟩, ⟨4255055443,8550030491,5127891347,[2161, 35932823]⟩, ⟨4255055443,8550030497,12722751329,[1361, 1373, 41651]⟩, ⟨4255055443,8550030503,7795428119,[11, 17, 19, 23, 37, 25801]⟩, ⟨4255055443,8550030509,3673990949,[13, 2729, 2204047]⟩, ⟨4255055443,8550030515,618984059,[111871, 700577]⟩],
  [⟨4255055443,8550030521,10674514313,[78555803663]⟩, ⟨4255055443,8550030527,1408914239,[7, 1831, 6143219]⟩, ⟨4255055443,8550030533,3439985165,[401, 196807363]⟩, ⟨4255055443,8550030539,12629403875,[10937, 7232527]⟩, ⟨4255055443,8550030545,11639372849,[29, 14591, 187373]⟩, ⟨4255055443,8550030551,7412487911,[373, 213050351]⟩, ⟨4255055443,8550030557,5958441845,[107, 744402049]⟩, ⟨4255055443,8550030563,3874425035,[79834539023]⟩, ⟨4255055443,8550030569,5093161817,[7, 11, 11, 317, 298021]⟩, ⟨4255055443,8550030575,6839046671,[103, 778664309]⟩, ⟨4255055443,8550030581,5476429661,[80386789283]⟩, ⟨4255055443,8550030587,5042507315,[13, 1451, 4271401]⟩, ⟨4255055443,8550030593,7627989761,[80756367383]⟩, ⟨4255055443,8550030599,2489041079,[80941580459]⟩, ⟨4255055443,8550030605,9483450821,[17, 4772180971]⟩, ⟨4255055443,8550030611,3915461915,[7, 11616122249]⟩],
  [⟨4255055443,8550030617,9419026217,[19, 64661, 66337]⟩, ⟨4255055443,8550030623,10595081951,[164357, 496999]⟩, ⟨4255055443,8550030629,2221782701,[229, 277, 1290683]⟩, ⟨4255055443,8550030635,4068522371,[11, 17203, 433639]⟩, ⟨4255055443,8550030641,8658426833,[23, 47, 1861, 40883]⟩, ⟨4255055443,8550030647,456206471,[41627, 1980289]⟩, ⟨4255055443,8550030653,3260719637,[7, 83, 142205263]⟩, ⟨4255055443,8550030659,1592743787,[82809310319]⟩, ⟨4255055443,8550030665,1584162041,[13, 13, 491110343]⟩, ⟨4255055443,8550030671,10446821807,[43, 4751, 407191]⟩, ⟨4255055443,8550030677,8231843837,[164627, 506449]⟩, ⟨4255055443,8550030683,8386759379,[83564373863]⟩, ⟨4255055443,8550030689,8332396193,[641, 1489, 87751]⟩, ⟨4255055443,8550030695,5232897623,[7, 59, 203253319]⟩, ⟨4255055443,8550030701,4696863845,[11, 27011, 283163]⟩, ⟨4255055443,8550030707,12194238395,[17, 127, 39056977]⟩],
  [⟨4255055443,8550030713,2241182921,[421, 200747363]⟩, ⟨4255055443,8550030719,11838071423,[29, 2920881151]⟩, ⟨4255055443,8550030725,4863972173,[37, 197, 11647243]⟩, ⟨4255055443,8550030731,1934074403,[19, 19, 235701503]⟩, ⟨4255055443,8550030737,3222750065,[7, 12182859809]⟩, ⟨4255055443,8550030743,9197924903,[13, 6574775591]⟩, ⟨4255055443,8550030749,4656418997,[197, 434844847]⟩, ⟨4255055443,8550030755,39255563,[53, 1619944819]⟩, ⟨4255055443,8550030761,9558611609,[101, 13033, 65371]⟩, ⟨4255055443,8550030767,5765880143,[11, 7840292953]⟩, ⟨4255055443,8550030773,4122781853,[229, 377452967]⟩, ⟨4255055443,8550030779,11308113779,[7, 7, 23, 293, 262349]⟩, ⟨4255055443,8550030785,2964976193,[19531, 4445477]⟩, ⟨4255055443,8550030791,11737207799,[443, 5233, 37537]⟩, ⟨4255055443,8550030797,11577530117,[71, 101, 151, 239, 337]⟩, ⟨4255055443,8550030803,10372530779,[149, 461, 877, 1451]⟩],
  [⟨4255055443,8550030809,10520334953,[17, 6299, 818093]⟩, ⟨4255055443,8550030815,5447147039,[39509, 2222263]⟩, ⟨4255055443,8550030821,11842541549,[7, 13, 24809, 38977]⟩, ⟨4255055443,8550030827,6135816899,[577, 152844599]⟩, ⟨4255055443,8550030833,7331132177,[11, 112559, 71387]⟩, ⟨4255055443,8550030839,12826489799,[541, 877, 186707]⟩, ⟨4255055443,8550030845,1366796117,[19, 251, 1051, 17713]⟩, ⟨4255055443,8550030851,8932097195,[241, 631, 585113]⟩, ⟨4255055443,8550030857,4304654393,[36269, 2458747]⟩, ⟨4255055443,8550030863,38670575,[7, 12767737589]⟩, ⟨4255055443,8550030869,6170394941,[89572323779]⟩, ⟨4255055443,8550030875,3184430099,[8689, 10331543]⟩, ⟨4255055443,8550030881,1825826273,[1051, 85603733]⟩, ⟨4255055443,8550030887,7419359639,[90168562763]⟩, ⟨4255055443,8550030893,5001503141,[29, 3116134327]⟩, ⟨4255055443,8550030899,9011531003,[11, 13, 73, 107, 81083]⟩],
  [⟨4255055443,8550030905,11973128201,[7, 12966777401]⟩, ⟨4255055443,8550030911,5799268799,[17, 5351038579]⟩, ⟨4255055443,8550030917,8659813517,[23, 607, 6530203]⟩, ⟨4255055443,8550030923,552876899,[47, 317, 1657, 3701]⟩, ⟨4255055443,8550030929,10458950321,[43, 2129536373]⟩]
]

private def row170 (i:ℕ):GapRow170 :=
  ((rows170[i/16]?.getD [])[i%16]?.getD ⟨0,0,0,[]⟩)

private def gap170 (i:ℕ):ℕ := 6*(i+1)
private def minSupport170 (d:ℕ):ℕ := max 4 (2*((d+511)/512))
private theorem minSupport_le170 {d k:ℕ}(hd:d ≤ 256*k)(hk:4 ≤ k)(he:Even k):
    minSupport170 d ≤ k:=by
  obtain ⟨a,ha⟩:=he
  unfold minSupport170
  apply max_le hk
  omega

private def twoMod170 (i:ℕ):ℕ := 2^(minSupport170 (gap170 i))
private def modulus170 (i:ℕ):ℕ := twoMod170 i*3
private def quotientBound170 (i f:ℕ):ℕ := f/(4096+gap170 i)
private def quotient170 (i f j:ℕ):ℕ :=
  ((row170 i).inverse*f)%modulus170 i+modulus170 i*j

private def quotientTest170 (i f j:ℕ):Bool :=
  let t:=quotient170 i f j
  let r:=f/t-gap170 i
  decide (0 < t ∧ t ≤ quotientBound170 i f ∧ f%t=0 ∧ r%12=11 ∧
    r%5≠0 ∧ r%7≠0 ∧ r%11≠0 ∧ r%13≠0 ∧ r%19≠0 ∧ r%29≠0 ∧ r%41≠0 ∧
    r≠162611 ∧ ¬(r=15055571 ∧ f/t=15056429))

private def factorTest170 (i f:ℕ):Bool :=
  decide (0 < f) &&
  (List.range (quotientBound170 i f/modulus170 i+1)).all (fun j=>!quotientTest170 i f j)

private def rowTest170 (i:ℕ):Bool :=
  if i < 1365 then
    decide ((row170 i).factors.prod=factor152 (i+1) ∧
      (row170 i).root%2=1 ∧ (row170 i).root < twoMod170 i ∧
      twoMod170 i∣dyadicCarrier158 (row170 i).root ∧
      (row170 i).residue%twoMod170 i=((row170 i).root+gap170 i)%twoMod170 i ∧
      (row170 i).residue%3=2 ∧
      ((row170 i).inverse*(row170 i).residue)%modulus170 i=1) &&
    (row170 i).factors.all (factorTest170 i)
  else true
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_0 :
    (List.range 8).all (fun a=>rowTest170 (0+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_1 :
    (List.range 8).all (fun a=>rowTest170 (8+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_2 :
    (List.range 8).all (fun a=>rowTest170 (16+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_3 :
    (List.range 8).all (fun a=>rowTest170 (24+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_4 :
    (List.range 8).all (fun a=>rowTest170 (32+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_5 :
    (List.range 8).all (fun a=>rowTest170 (40+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_6 :
    (List.range 8).all (fun a=>rowTest170 (48+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_7 :
    (List.range 8).all (fun a=>rowTest170 (56+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_8 :
    (List.range 8).all (fun a=>rowTest170 (64+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_9 :
    (List.range 8).all (fun a=>rowTest170 (72+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_10 :
    (List.range 8).all (fun a=>rowTest170 (80+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_11 :
    (List.range 8).all (fun a=>rowTest170 (88+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_12 :
    (List.range 8).all (fun a=>rowTest170 (96+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_13 :
    (List.range 8).all (fun a=>rowTest170 (104+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_14 :
    (List.range 8).all (fun a=>rowTest170 (112+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_15 :
    (List.range 8).all (fun a=>rowTest170 (120+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_16 :
    (List.range 8).all (fun a=>rowTest170 (128+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_17 :
    (List.range 8).all (fun a=>rowTest170 (136+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_18 :
    (List.range 8).all (fun a=>rowTest170 (144+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_19 :
    (List.range 8).all (fun a=>rowTest170 (152+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_20 :
    (List.range 8).all (fun a=>rowTest170 (160+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_21 :
    (List.range 8).all (fun a=>rowTest170 (168+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_22 :
    (List.range 8).all (fun a=>rowTest170 (176+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_23 :
    (List.range 8).all (fun a=>rowTest170 (184+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_24 :
    (List.range 8).all (fun a=>rowTest170 (192+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_25 :
    (List.range 8).all (fun a=>rowTest170 (200+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_26 :
    (List.range 8).all (fun a=>rowTest170 (208+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_27 :
    (List.range 8).all (fun a=>rowTest170 (216+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_28 :
    (List.range 8).all (fun a=>rowTest170 (224+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_29 :
    (List.range 8).all (fun a=>rowTest170 (232+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_30 :
    (List.range 8).all (fun a=>rowTest170 (240+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_31 :
    (List.range 8).all (fun a=>rowTest170 (248+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_32 :
    (List.range 8).all (fun a=>rowTest170 (256+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_33 :
    (List.range 8).all (fun a=>rowTest170 (264+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_34 :
    (List.range 8).all (fun a=>rowTest170 (272+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_35 :
    (List.range 8).all (fun a=>rowTest170 (280+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_36 :
    (List.range 8).all (fun a=>rowTest170 (288+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_37 :
    (List.range 8).all (fun a=>rowTest170 (296+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_38 :
    (List.range 8).all (fun a=>rowTest170 (304+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_39 :
    (List.range 8).all (fun a=>rowTest170 (312+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_40 :
    (List.range 8).all (fun a=>rowTest170 (320+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_41 :
    (List.range 8).all (fun a=>rowTest170 (328+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_42 :
    (List.range 8).all (fun a=>rowTest170 (336+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_43 :
    (List.range 8).all (fun a=>rowTest170 (344+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_44 :
    (List.range 8).all (fun a=>rowTest170 (352+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_45 :
    (List.range 8).all (fun a=>rowTest170 (360+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_46 :
    (List.range 8).all (fun a=>rowTest170 (368+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_47 :
    (List.range 8).all (fun a=>rowTest170 (376+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_48 :
    (List.range 8).all (fun a=>rowTest170 (384+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_49 :
    (List.range 8).all (fun a=>rowTest170 (392+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_50 :
    (List.range 8).all (fun a=>rowTest170 (400+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_51 :
    (List.range 8).all (fun a=>rowTest170 (408+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_52 :
    (List.range 8).all (fun a=>rowTest170 (416+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_53 :
    (List.range 8).all (fun a=>rowTest170 (424+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_54 :
    (List.range 8).all (fun a=>rowTest170 (432+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_55 :
    (List.range 8).all (fun a=>rowTest170 (440+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_56 :
    (List.range 8).all (fun a=>rowTest170 (448+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_57 :
    (List.range 8).all (fun a=>rowTest170 (456+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_58 :
    (List.range 8).all (fun a=>rowTest170 (464+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_59 :
    (List.range 8).all (fun a=>rowTest170 (472+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_60 :
    (List.range 8).all (fun a=>rowTest170 (480+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_61 :
    (List.range 8).all (fun a=>rowTest170 (488+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_62 :
    (List.range 8).all (fun a=>rowTest170 (496+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_63 :
    (List.range 8).all (fun a=>rowTest170 (504+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_64 :
    (List.range 8).all (fun a=>rowTest170 (512+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_65 :
    (List.range 8).all (fun a=>rowTest170 (520+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_66 :
    (List.range 8).all (fun a=>rowTest170 (528+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_67 :
    (List.range 8).all (fun a=>rowTest170 (536+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_68 :
    (List.range 8).all (fun a=>rowTest170 (544+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_69 :
    (List.range 8).all (fun a=>rowTest170 (552+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_70 :
    (List.range 8).all (fun a=>rowTest170 (560+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_71 :
    (List.range 8).all (fun a=>rowTest170 (568+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_72 :
    (List.range 8).all (fun a=>rowTest170 (576+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_73 :
    (List.range 8).all (fun a=>rowTest170 (584+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_74 :
    (List.range 8).all (fun a=>rowTest170 (592+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_75 :
    (List.range 8).all (fun a=>rowTest170 (600+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_76 :
    (List.range 8).all (fun a=>rowTest170 (608+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_77 :
    (List.range 8).all (fun a=>rowTest170 (616+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_78 :
    (List.range 8).all (fun a=>rowTest170 (624+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_79 :
    (List.range 8).all (fun a=>rowTest170 (632+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_80 :
    (List.range 8).all (fun a=>rowTest170 (640+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_81 :
    (List.range 8).all (fun a=>rowTest170 (648+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_82 :
    (List.range 8).all (fun a=>rowTest170 (656+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_83 :
    (List.range 8).all (fun a=>rowTest170 (664+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_84 :
    (List.range 8).all (fun a=>rowTest170 (672+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_85 :
    (List.range 8).all (fun a=>rowTest170 (680+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_86 :
    (List.range 8).all (fun a=>rowTest170 (688+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_87 :
    (List.range 8).all (fun a=>rowTest170 (696+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_88 :
    (List.range 8).all (fun a=>rowTest170 (704+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_89 :
    (List.range 8).all (fun a=>rowTest170 (712+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_90 :
    (List.range 8).all (fun a=>rowTest170 (720+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_91 :
    (List.range 8).all (fun a=>rowTest170 (728+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_92 :
    (List.range 8).all (fun a=>rowTest170 (736+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_93 :
    (List.range 8).all (fun a=>rowTest170 (744+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_94 :
    (List.range 8).all (fun a=>rowTest170 (752+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_95 :
    (List.range 8).all (fun a=>rowTest170 (760+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_96 :
    (List.range 8).all (fun a=>rowTest170 (768+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_97 :
    (List.range 8).all (fun a=>rowTest170 (776+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_98 :
    (List.range 8).all (fun a=>rowTest170 (784+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_99 :
    (List.range 8).all (fun a=>rowTest170 (792+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_100 :
    (List.range 8).all (fun a=>rowTest170 (800+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_101 :
    (List.range 8).all (fun a=>rowTest170 (808+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_102 :
    (List.range 8).all (fun a=>rowTest170 (816+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_103 :
    (List.range 8).all (fun a=>rowTest170 (824+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_104 :
    (List.range 8).all (fun a=>rowTest170 (832+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_105 :
    (List.range 8).all (fun a=>rowTest170 (840+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_106 :
    (List.range 8).all (fun a=>rowTest170 (848+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_107 :
    (List.range 8).all (fun a=>rowTest170 (856+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_108 :
    (List.range 8).all (fun a=>rowTest170 (864+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_109 :
    (List.range 8).all (fun a=>rowTest170 (872+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_110 :
    (List.range 8).all (fun a=>rowTest170 (880+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_111 :
    (List.range 8).all (fun a=>rowTest170 (888+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_112 :
    (List.range 8).all (fun a=>rowTest170 (896+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_113 :
    (List.range 8).all (fun a=>rowTest170 (904+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_114 :
    (List.range 8).all (fun a=>rowTest170 (912+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_115 :
    (List.range 8).all (fun a=>rowTest170 (920+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_116 :
    (List.range 8).all (fun a=>rowTest170 (928+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_117 :
    (List.range 8).all (fun a=>rowTest170 (936+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_118 :
    (List.range 8).all (fun a=>rowTest170 (944+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_119 :
    (List.range 8).all (fun a=>rowTest170 (952+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_120 :
    (List.range 8).all (fun a=>rowTest170 (960+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_121 :
    (List.range 8).all (fun a=>rowTest170 (968+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_122 :
    (List.range 8).all (fun a=>rowTest170 (976+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_123 :
    (List.range 8).all (fun a=>rowTest170 (984+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_124 :
    (List.range 8).all (fun a=>rowTest170 (992+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_125 :
    (List.range 8).all (fun a=>rowTest170 (1000+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_126 :
    (List.range 8).all (fun a=>rowTest170 (1008+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_127 :
    (List.range 8).all (fun a=>rowTest170 (1016+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_128 :
    (List.range 8).all (fun a=>rowTest170 (1024+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_129 :
    (List.range 8).all (fun a=>rowTest170 (1032+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_130 :
    (List.range 8).all (fun a=>rowTest170 (1040+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_131 :
    (List.range 8).all (fun a=>rowTest170 (1048+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_132 :
    (List.range 8).all (fun a=>rowTest170 (1056+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_133 :
    (List.range 8).all (fun a=>rowTest170 (1064+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_134 :
    (List.range 8).all (fun a=>rowTest170 (1072+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_135 :
    (List.range 8).all (fun a=>rowTest170 (1080+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_136 :
    (List.range 8).all (fun a=>rowTest170 (1088+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_137 :
    (List.range 8).all (fun a=>rowTest170 (1096+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_138 :
    (List.range 8).all (fun a=>rowTest170 (1104+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_139 :
    (List.range 8).all (fun a=>rowTest170 (1112+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_140 :
    (List.range 8).all (fun a=>rowTest170 (1120+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_141 :
    (List.range 8).all (fun a=>rowTest170 (1128+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_142 :
    (List.range 8).all (fun a=>rowTest170 (1136+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_143 :
    (List.range 8).all (fun a=>rowTest170 (1144+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_144 :
    (List.range 8).all (fun a=>rowTest170 (1152+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_145 :
    (List.range 8).all (fun a=>rowTest170 (1160+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_146 :
    (List.range 8).all (fun a=>rowTest170 (1168+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_147 :
    (List.range 8).all (fun a=>rowTest170 (1176+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_148 :
    (List.range 8).all (fun a=>rowTest170 (1184+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_149 :
    (List.range 8).all (fun a=>rowTest170 (1192+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_150 :
    (List.range 8).all (fun a=>rowTest170 (1200+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_151 :
    (List.range 8).all (fun a=>rowTest170 (1208+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_152 :
    (List.range 8).all (fun a=>rowTest170 (1216+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_153 :
    (List.range 8).all (fun a=>rowTest170 (1224+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_154 :
    (List.range 8).all (fun a=>rowTest170 (1232+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_155 :
    (List.range 8).all (fun a=>rowTest170 (1240+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_156 :
    (List.range 8).all (fun a=>rowTest170 (1248+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_157 :
    (List.range 8).all (fun a=>rowTest170 (1256+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_158 :
    (List.range 8).all (fun a=>rowTest170 (1264+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_159 :
    (List.range 8).all (fun a=>rowTest170 (1272+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_160 :
    (List.range 8).all (fun a=>rowTest170 (1280+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_161 :
    (List.range 8).all (fun a=>rowTest170 (1288+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_162 :
    (List.range 8).all (fun a=>rowTest170 (1296+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_163 :
    (List.range 8).all (fun a=>rowTest170 (1304+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_164 :
    (List.range 8).all (fun a=>rowTest170 (1312+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_165 :
    (List.range 8).all (fun a=>rowTest170 (1320+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_166 :
    (List.range 8).all (fun a=>rowTest170 (1328+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_167 :
    (List.range 8).all (fun a=>rowTest170 (1336+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_168 :
    (List.range 8).all (fun a=>rowTest170 (1344+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_169 :
    (List.range 8).all (fun a=>rowTest170 (1352+a))=true:=by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem block170_170 :
    (List.range 8).all (fun a=>rowTest170 (1360+a))=true:=by decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 12000000 in
private theorem row_block170 (b:ℕ)(hb:b < 171):
    (List.range 8).all (fun a=>rowTest170 (8*b+a))=true:=by
  interval_cases b
  · exact block170_0
  · exact block170_1
  · exact block170_2
  · exact block170_3
  · exact block170_4
  · exact block170_5
  · exact block170_6
  · exact block170_7
  · exact block170_8
  · exact block170_9
  · exact block170_10
  · exact block170_11
  · exact block170_12
  · exact block170_13
  · exact block170_14
  · exact block170_15
  · exact block170_16
  · exact block170_17
  · exact block170_18
  · exact block170_19
  · exact block170_20
  · exact block170_21
  · exact block170_22
  · exact block170_23
  · exact block170_24
  · exact block170_25
  · exact block170_26
  · exact block170_27
  · exact block170_28
  · exact block170_29
  · exact block170_30
  · exact block170_31
  · exact block170_32
  · exact block170_33
  · exact block170_34
  · exact block170_35
  · exact block170_36
  · exact block170_37
  · exact block170_38
  · exact block170_39
  · exact block170_40
  · exact block170_41
  · exact block170_42
  · exact block170_43
  · exact block170_44
  · exact block170_45
  · exact block170_46
  · exact block170_47
  · exact block170_48
  · exact block170_49
  · exact block170_50
  · exact block170_51
  · exact block170_52
  · exact block170_53
  · exact block170_54
  · exact block170_55
  · exact block170_56
  · exact block170_57
  · exact block170_58
  · exact block170_59
  · exact block170_60
  · exact block170_61
  · exact block170_62
  · exact block170_63
  · exact block170_64
  · exact block170_65
  · exact block170_66
  · exact block170_67
  · exact block170_68
  · exact block170_69
  · exact block170_70
  · exact block170_71
  · exact block170_72
  · exact block170_73
  · exact block170_74
  · exact block170_75
  · exact block170_76
  · exact block170_77
  · exact block170_78
  · exact block170_79
  · exact block170_80
  · exact block170_81
  · exact block170_82
  · exact block170_83
  · exact block170_84
  · exact block170_85
  · exact block170_86
  · exact block170_87
  · exact block170_88
  · exact block170_89
  · exact block170_90
  · exact block170_91
  · exact block170_92
  · exact block170_93
  · exact block170_94
  · exact block170_95
  · exact block170_96
  · exact block170_97
  · exact block170_98
  · exact block170_99
  · exact block170_100
  · exact block170_101
  · exact block170_102
  · exact block170_103
  · exact block170_104
  · exact block170_105
  · exact block170_106
  · exact block170_107
  · exact block170_108
  · exact block170_109
  · exact block170_110
  · exact block170_111
  · exact block170_112
  · exact block170_113
  · exact block170_114
  · exact block170_115
  · exact block170_116
  · exact block170_117
  · exact block170_118
  · exact block170_119
  · exact block170_120
  · exact block170_121
  · exact block170_122
  · exact block170_123
  · exact block170_124
  · exact block170_125
  · exact block170_126
  · exact block170_127
  · exact block170_128
  · exact block170_129
  · exact block170_130
  · exact block170_131
  · exact block170_132
  · exact block170_133
  · exact block170_134
  · exact block170_135
  · exact block170_136
  · exact block170_137
  · exact block170_138
  · exact block170_139
  · exact block170_140
  · exact block170_141
  · exact block170_142
  · exact block170_143
  · exact block170_144
  · exact block170_145
  · exact block170_146
  · exact block170_147
  · exact block170_148
  · exact block170_149
  · exact block170_150
  · exact block170_151
  · exact block170_152
  · exact block170_153
  · exact block170_154
  · exact block170_155
  · exact block170_156
  · exact block170_157
  · exact block170_158
  · exact block170_159
  · exact block170_160
  · exact block170_161
  · exact block170_162
  · exact block170_163
  · exact block170_164
  · exact block170_165
  · exact block170_166
  · exact block170_167
  · exact block170_168
  · exact block170_169
  · exact block170_170

private theorem row_check170 (i:ℕ)(hi:i < 1365):
    ((row170 i).factors.prod=factor152 (i+1) ∧
      (row170 i).root%2=1 ∧ (row170 i).root < twoMod170 i ∧
      twoMod170 i∣dyadicCarrier158 (row170 i).root ∧
      (row170 i).residue%twoMod170 i=((row170 i).root+gap170 i)%twoMod170 i ∧
      (row170 i).residue%3=2 ∧
      ((row170 i).inverse*(row170 i).residue)%modulus170 i=1) ∧
    (row170 i).factors.all (factorTest170 i)=true:=by
  have hb:i/8 < 171:=by omega
  have H:=List.all_eq_true.mp (row_block170 (i/8) hb) (i%8)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have E:8*(i/8)+i%8=i:=by omega
  rw[E] at H
  unfold rowTest170 at H
  rw[if_pos hi] at H
  obtain ⟨hl,hr⟩:=Bool.and_eq_true_iff.mp H
  exact ⟨of_decide_eq_true hl,hr⟩

private theorem prime_divides_member170 {p:ℕ}(hp:p.Prime)(l:List ℕ)
    (hD:p∣l.prod):∃ f∈l,p∣f:=by
  induction l with
  | nil=>simp at hD
         exact False.elim (hp.ne_one hD)
  | cons a l ih=>
    rw[List.prod_cons] at hD
    rcases hp.dvd_mul.mp hD with h|h
    · exact ⟨a,by simp,h⟩
    · obtain ⟨f,hf,hdiv⟩:=ih h
      exact ⟨f,List.mem_cons_of_mem _ hf,hdiv⟩

private theorem not_small_divisor170 {r q:ℕ}(hr:r.Prime)(hR:4096 ≤ r)
    (hq:2 ≤ q)(hq':q ≤ 41):r%q≠0:=by
  intro H
  have I:q∣r:=Nat.dvd_of_mod_eq_zero H
  have J:q=r:=(Nat.dvd_prime_two_le hr hq).mp I
  omega

set_option maxHeartbeats 3000000 in
/-- CRT-lifted quotient certificate. Checked factor products require no prime
factorization or primality certificates. Any prime p must divide some factor,
and its complementary divisor belongs to one residue class modulo 3·2^k₀.
The only lower prime bases surviving the row test are two explicit constants. -/
theorem far_finite170 {r p d k:ℕ}(hrP:r.Prime)(hp:p.Prime)(hr:4096 ≤ r)(hr12:r%12=11)(ho:Odd r)
    (hD:p=r+d)(hd:0 < d)(hd6:6∣d)(hdK:d ≤ 256*k)
    (hk:4 ≤ k)(hkU:k ≤ 32)(he:Even k)(hF:2^k∣dyadicCarrier158 r)
    (hP:p∣d^3+d^2+6*d-6):r=162611 ∨ (r=15055571 ∧ p=15056429):=by
  by_contra hR
  have hR1:r≠162611:=fun H=>hR (Or.inl H)
  have hR2:¬(r=15055571 ∧ p=15056429):=fun H=>hR (Or.inr H)
  have hdM:d%6=0:=Nat.mod_eq_zero_of_dvd hd6
  have hdU:d ≤ 8190:=by omega
  let i:=d/6-1
  have hi:i < 1365:=by dsimp[i];omega
  have hI:d=gap170 i:=by dsimp[i,gap170];omega
  obtain ⟨⟨hProd,hRootOdd,hRootBound,hRootDiv,hRes,hRes3,hInv⟩,hTests⟩:=row_check170 i hi
  have hPoly:6*factor152 (i+1)=d^3+d^2+6*d-6:=by
    rw[←factor_identity152 (e:=i+1) (by omega)]
    change (gap170 i)^3+(gap170 i)^2+6*gap170 i-6=d^3+d^2+6*d-6
    rw[←hI]
  have hD6:p∣6*factor152 (i+1):=by rwa[hPoly]
  have hNot:¬p∣6:=by
    intro I
    have H:=Nat.le_of_dvd (by decide:0 < (6:ℕ)) I
    omega
  have hDiv:p∣(row170 i).factors.prod:=by rw[hProd];exact (hp.dvd_mul.mp hD6).resolve_left hNot
  obtain ⟨f,hf,hdiv⟩:=prime_divides_member170 hp (row170 i).factors hDiv
  obtain ⟨t,ht⟩:=hdiv
  have hrow:=List.all_eq_true.mp hTests f hf
  unfold factorTest170 at hrow
  obtain ⟨hFpos,hTests⟩:=Bool.and_eq_true_iff.mp hrow
  have hfpos:0 < f:=of_decide_eq_true hFpos
  have htpos:0 < t:=by
    by_contra! h
    have H:t=0:=by omega
    rw[H,mul_zero] at ht
    omega
  have hMin:minSupport170 (gap170 i) ≤ k:=by rw[←hI];exact minSupport_le170 hdK hk he
  have hD' : twoMod170 i∣dyadicCarrier158 r:=(pow_dvd_pow 2 hMin).trans hF
  have hMod:1 < modulus170 i:=by
    unfold modulus170 twoMod170
    have H:4 ≤ minSupport170 (gap170 i):=le_max_left _ _
    have I:2^4 ≤ 2^(minSupport170 (gap170 i)):=Nat.pow_le_pow_right (by decide:0 < 2) H
    omega
  have hRootEq:r≡(row170 i).root [MOD twoMod170 i]:=
    dyadic_unique160 ho (Nat.odd_iff.mpr hRootOdd) hD' hRootDiv
  have hPmod:p≡(row170 i).root+gap170 i [MOD twoMod170 i]:=by
    rw[hD,hI]
    exact hRootEq.add (Nat.ModEq.refl _)
  have hPmod':p≡(row170 i).residue [MOD twoMod170 i]:=hPmod.trans hRes.symm
  have hPmod3:p≡(row170 i).residue [MOD 3]:=by
    unfold Nat.ModEq
    rw[hRes3]
    omega
  have hCP:(twoMod170 i).Coprime 3:=(by decide:Nat.Coprime 2 3).pow_left _
  have hPmodFull:p≡(row170 i).residue [MOD modulus170 i]:=
    (Nat.modEq_and_modEq_iff_modEq_mul hCP).mp ⟨hPmod',hPmod3⟩
  have hInvEq:(row170 i).inverse*(row170 i).residue≡1 [MOD modulus170 i]:=by
    unfold Nat.ModEq
    rw[hInv,Nat.mod_eq_of_lt hMod]
  have hA:=((Nat.ModEq.refl (row170 i).inverse).mul hPmodFull).trans hInvEq
  have hB:=hA.mul_right t
  rw[mul_assoc,←ht,one_mul] at hB
  have htmod:t%modulus170 i=((row170 i).inverse*f)%modulus170 i:=hB.symm
  let j:=t/modulus170 i
  have hq:quotient170 i f j=t:=by
    unfold quotient170
    rw[←htmod]
    exact Nat.mod_add_div t (modulus170 i)
  have hpL:4096+gap170 i ≤ p:=by omega
  have hMul:=Nat.mul_le_mul_right t hpL
  rw[←ht] at hMul
  have hT:t ≤ quotientBound170 i f:=(Nat.le_div_iff_mul_le (by omega)).2 (by simpa only[mul_comm] using hMul)
  have hj:j < quotientBound170 i f/modulus170 i+1:=by
    dsimp[j]
    have := Nat.div_le_div_right (c:=modulus170 i) hT
    omega
  have hNo:=List.all_eq_true.mp hTests j (List.mem_range.mpr hj)
  have hYes:quotientTest170 i f j=true:=by
    unfold quotientTest170
    dsimp only
    rw[hq]
    have hfdiv:f%t=0:=Nat.mod_eq_zero_of_dvd ⟨p,by rw[ht,mul_comm]⟩
    have hfquot:f/t=p:=by rw[ht,Nat.mul_div_cancel _ htpos]
    rw[hfquot,←hI,show p-d=r by omega]
    exact decide_eq_true ⟨htpos,hT,hfdiv,hr12,
      not_small_divisor170 hrP hr (q:=5) (by decide) (by decide),
      not_small_divisor170 hrP hr (q:=7) (by decide) (by decide),
      not_small_divisor170 hrP hr (q:=11) (by decide) (by decide),
      not_small_divisor170 hrP hr (q:=13) (by decide) (by decide),
      not_small_divisor170 hrP hr (q:=19) (by decide) (by decide),
      not_small_divisor170 hrP hr (q:=29) (by decide) (by decide),
      not_small_divisor170 hrP hr (q:=41) (by decide) (by decide),
      hR1,hR2⟩
  rw[hYes] at hNo
  contradiction

private theorem eliminate_first170 {k:ℕ}(hk:4≤k)(he:Even k)
    (h9:(162611:ℕ)%9=2^(k+1)%9)(hD:2^k∣dyadicCarrier158 162611):False:=by
  have K:k<6:=by
    by_contra! H
    exact (by decide:¬2^6∣dyadicCarrier158 162611) ((pow_dvd_pow 2 H).trans hD)
  obtain ⟨a,ha⟩:=he
  have E:k=4:=by omega
  rw[E] at h9
  norm_num at h9

private theorem eliminate_second170 {q B:ℕ}(hq:q.Prime)(_hB:0<B)
    (hBM:B*(15056429*q)=carrier152 15055571)
    (hLo:15055571*(15056429-1)<(15056429-15055571)*q):False:=by
  have H: B*q=226657286137538:=by
    have I:carrier152 15055571=15056429*226657286137538:=by decide
    rw[I] at hBM
    have E:15056429*(B*q)=15056429*226657286137538:=by nlinarith only[hBM]
    exact Nat.eq_of_mul_eq_mul_left (by decide) E
  have hDiv:q∣(2*5647*36913*543679:ℕ):=by
    have h:q∣226657286137538:=⟨B,by rw[←H,mul_comm]⟩
    exact h
  have hQ:q≤543679:=by
    rcases hq.dvd_mul.mp hDiv with h|h
    · rcases hq.dvd_mul.mp h with h|h
      · rcases hq.dvd_mul.mp h with h|h
        · exact (Nat.le_of_dvd (by decide:0<(2:ℕ)) h).trans (by decide)
        · exact (Nat.le_of_dvd (by decide:0<(5647:ℕ)) h).trans (by decide)
      · exact (Nat.le_of_dvd (by decide:0<(36913:ℕ)) h).trans (by decide)
    · exact Nat.le_of_dvd (by decide:0<(543679:ℕ)) h
  omega

/-- Entire ordered two-square sector with gap at most 256 times support is
impossible. The CRT certificate leaves two explicit prime-base candidates:
one violates the ternary congruence, and one cannot possess a large prime q
dividing the carrier. -/
theorem gap_lower170 {r p q B k:ℕ}(hr:r.Prime)(hp:p.Prime)(hq:q.Prime)(hrp:r<p)
    (hR:4096≤r)(hr12:r%12=11)(hr24:r%24=11)(hp6:p%6=5)
    (hk:4≤k)(hk0:k<4*Nat.clog 2 r+2)(he:Even k)(h9:r%9=2^(k+1)%9)
    (hDy:2^k∣dyadicCarrier158 r)(hGapD:p∣(p-r)^3+(p-r)^2+6*(p-r)-6)
    (hB:0<B)(hBM:B*(p*q)=carrier152 r)(hLo:r*(p-1)<(p-r)*q):
    256*k<p-r:=by
  by_contra! hD
  have hpos:0<p-r:=Nat.sub_pos_of_lt hrp
  have hBound:=far_polynomial170 hrp hpos hGapD hD
  have hKU:=far_support170 hr hr24 hR hk0 he h9 hDy hBound
  have hDiv:6∣p-r:=Nat.dvd_of_mod_eq_zero (by omega)
  have ho:Odd r:=Nat.odd_iff.mpr (by omega)
  have H:=far_finite170 hr hp hR hr12 ho (Nat.add_sub_of_le hrp.le).symm hpos hDiv hD hk hKU he hDy hGapD
  rcases H with H|⟨H1,H2⟩
  · rw[H] at h9 hDy
    exact eliminate_first170 hk he h9 hDy
  · rw[H1,H2] at hBM hLo
    exact eliminate_second170 hq hB hBM hLo

private theorem residue_B166 {r p q B:ℕ}(hr:r%12=11)(hp:p%6=5)(hq:q%6=5)
    (hBM:B*(p*q)=carrier152 r):B%12=10:=by
  have E:carrier152 r%12=10:=by
    unfold carrier152
    have H:(r-1)%12=10:=by omega
    rw[Nat.add_mod (r^2*(r-1)+6*r) 6 12,Nat.add_mod (r^2*(r-1)) (6*r) 12,
      Nat.mul_mod (r^2) (r-1) 12,Nat.pow_mod r 2 12,hr,H,Nat.mul_mod 6 r 12,hr]
  have J:(B*(p*q))%12=10:=by rw[hBM,E]
  rw[Nat.mul_mod B (p*q) 12,Nat.mul_mod p q 12] at J
  have P:p%12=5 ∨ p%12=11:=by omega
  have Q:q%12=5 ∨ q%12=11:=by omega
  rcases P with P|P <;> rcases Q with Q|Q <;> rw[P,Q] at J <;> norm_num at J <;> omega

private theorem near_ratio166 {r p B:ℕ}(hr:4096 ≤ r)(hp:p < 3*r)(hB:0 < B)
    (h:(p-r)*carrier152 r < 2*r*p*(p-1)*B):p-r < 19*B:=by
  by_contra! hD
  have h1:19*B*carrier152 r ≤ (p-r)*carrier152 r:=Nat.mul_le_mul_right _ hD
  have hr0:0 < r:=by omega
  have hA:r^2*(r-1) ≤ carrier152 r:=by unfold carrier152;omega
  have h2:=Nat.mul_le_mul_left (19*B) hA
  have hp1:p-1 ≤ 3*r:=by omega
  have h3:=Nat.mul_le_mul hp.le hp1
  have h4:=Nat.mul_le_mul_left (2*r*B) h3
  have h5:18*r^3 < 19*r^2*(r-1):=by
    have H:18*r < 19*(r-1):=by omega
    have I:=Nat.mul_lt_mul_of_pos_left H (pow_pos hr0 2)
    nlinarith only[I]
  have h6:=Nat.mul_lt_mul_of_pos_right h5 hB
  nlinarith only[h,h1,h2,h4,h6]

private theorem six_gap166 {p r:ℕ}(hr:r%12=11)(hp:p%6=5)(hrp:r<p):6∣p-r:=by
  apply Nat.dvd_of_mod_eq_zero
  omega

/-- The strict quarter-gap witness bounds the lower base gap by less than
seven carrier quotients, improving the previous broad factor eleven. -/
theorem gap_ratio169 {r p q B:ℕ}(hr:4096 ≤ r)(hp:7*p < 16*r)
    (hp0:0 < p)(hB:0 < B)(hBM:B*(p*q)=carrier152 r)
    (hGap:3*(p-r)*q < 4*r*(p-1)):p-r < 7*B:=by
  have hr0:0 < r:=by omega
  have hC:1024*r^3 < 1029*carrier152 r:=by
    have H:1024*r < 1029*(r-1):=by omega
    have I:=Nat.mul_lt_mul_of_pos_left H (pow_pos hr0 2)
    have J:r^2*(r-1) ≤ carrier152 r:=by unfold carrier152;omega
    have K:=Nat.mul_le_mul_left 1029 J
    nlinarith only[I,K]
  have hP:49*p*(p-1) ≤ 256*r^2:=by
    have I:=Nat.mul_le_mul hp.le (show 7*(p-1) ≤ 16*r from
      (Nat.mul_le_mul_left 7 (Nat.sub_le _ _)).trans hp.le)
    nlinarith only[I]
  have hD:3*(p-r)*carrier152 r < 4*r*p*(p-1)*B:=by
    have I:=Nat.mul_lt_mul_of_pos_right hGap (Nat.mul_pos hp0 hB)
    rw[←hBM]
    nlinarith only[I]
  by_contra! h
  have E:=Nat.mul_le_mul_right (147*carrier152 r) h
  have F:=Nat.mul_lt_mul_of_pos_right hC hB
  have H:=Nat.mul_lt_mul_of_pos_left hD (by decide:0<(49:ℕ))
  have J:=Nat.mul_le_mul_right (4*r*B) hP
  nlinarith only[E,F,H,J]

/-- In a surviving broad two-square configuration the normalized gap lies
strictly below the quarter-gap threshold. This excludes every configuration
with at least a quarter of d*q as excess E. -/
private def NarrowSector168 (u r j d : ℕ) : Prop :=
  j=1 ∧ d=1 ∧ 4096≤r ∧ ∃ p q m B:ℕ,
    BroadWitness158 u r p q m ∧ 0<B ∧ B*(p*q)=carrier152 r ∧
    4*(p*q-r*(p+q-1)) < (p-r)*q ∧
    3*(p-r)*q < 4*r*(p-1) ∧ p-r < 7*B ∧ 256*m.primeFactors.card < p-r

set_option maxHeartbeats 1500000 in
/-- Every surviving broad two-square witness is actually in the strict
near-gap sector. The whole complementary far branch is eliminated by
the count bound and exact finite certificate. -/
theorem broad_close_narrow169 {u r s j d:ℕ}(hr:r.Prime)(hr4:r%4=3)
    (hab:u+6=r^(2*j)*s^d)(H:BroadRefined164 u r s j d):CloseSector152 u r j d ∧ NarrowSector168 u r j d:=by
  obtain ⟨hj,hd,hR,p,q,m,B,hW,hB,hQuarter,hBd,hBM,hE1,hGapD,hSigned,
    hDy,hK,hSharp,hAsym,hP,hS,hCP,hCS,hMres,hCRT,hSU,hCommon,hSres,hSU',
    hExtra,hPhiG,hSigmaG,hOrder,hCloseOrder,hNew,hExact,hTern,hSupportM,hSupportS,hSupportD,hSupportGap,hIntGap⟩:=H
  have hW' := hW
  clear hSigned hAsym hP hS hCP hCS hMres hCRT hSU hCommon hSres hSU' hPhiG hSigmaG hOrder hCloseOrder hNew hExact hSupportM hSupportS hSupportD hIntGap
  obtain ⟨hp,hq,hrp,hpq,hm,hcp,hcq,hU,hE⟩:=hW
  obtain ⟨hr3,hp3,hq3,_,_,he,hCard,_,h9,_⟩:=hTern
  have hOddR:Odd r:=Nat.odd_iff.mpr (by omega)
  have hOddP:Odd p:=hp.odd_of_ne_two (by omega)
  have hOddQ:Odd q:=hq.odd_of_ne_two (by omega)
  have hp6:p%6=5:=by have J:=Nat.odd_iff.mp hOddP;omega
  have hq6:q%6=5:=by have J:=Nat.odd_iff.mp hOddQ;omega
  have hr12:r%12=11:=by omega
  have hr8:r%8=3:=root_mod_eight162 hOddR ((pow_dvd_pow 2 (show 3 ≤ m.primeFactors.card by omega)).trans hDy)
  have hr24:r%24=11:=by omega
  have hp3r:p < 3*r:=by omega
  have hLo:r*(p-1) < (p-r)*q:=by
    zify[show 1 ≤ p+q by omega,hp.one_le,hrp.le] at hE1 ⊢
    nlinarith only[hE1]
  have hGapLower:=gap_lower170 hr hp hq hrp hR hr12 hr24 hp6 hCard hK he h9 hDy hGapD hB hBM hLo
  have hQuarterGap:4*(p*q-r*(p+q-1)) < (p-r)*q:=by
    by_contra! hFar
    have hD:=far_gap168 hR hrp hpq hp3r hSharp hCard hE1 hFar hSupportGap
    omega
  have hQuarterGap' :3*(p-r)*q < 4*r*(p-1):=by
    have H0: r*(p+q-1) ≤ p*q := hE1.le
    zify[H0,show 1≤p+q by omega,hp.one_le,hrp.le] at hQuarterGap ⊢
    nlinarith only[hQuarterGap]
  have hRatio:=gap_ratio169 hR hSharp hp.pos hB hBM hQuarterGap'
  have hClose:(p-r)*q < 2*r*(p-1):=by
    nlinarith only[hQuarterGap',show 0≤r*(p-1) by omega]
  have hL:r*p*(p-1)*B < (p-r)*carrier152 r:=by
    have I:=Nat.mul_lt_mul_of_pos_right hLo (Nat.mul_pos hp.pos hB)
    rw[←hBM]
    nlinarith only[I]
  have hHi:(p-r)*carrier152 r < 2*r*p*(p-1)*B:=by
    have I:=Nat.mul_lt_mul_of_pos_right hClose (Nat.mul_pos hp.pos hB)
    rw[←hBM]
    nlinarith only[I]
  have hNear:=near_ratio166 hR hp3r hB hHi
  have hB12:=residue_B166 hr12 hp6 hq6 hBM
  have hAB:u+6=r^2*s:=by simpa[hj,hd] using hab
  have hUW:u=(p*q)^2*m:=by rw[hU];ring
  have hMod:=cofactor_square_residue158 (s:=s) hr (by omega) hBM (by rw[←hUW];exact hAB)
  obtain ⟨hc,hsSep,hmass,hmSigma,hSb,hSbig,hDnew,hRet,_⟩:=hExtra
  dsimp only at hRet
  have hDef:(p*q-r*(p+q-1))^2*(p*q)*r^3 ≤ m.primeFactors.card*(r^2+64)*(p*q)^3:=by
    have I:(p*q-r*(p+q-1))^2*(p*q)*r^6 ≤ m.primeFactors.card*(r^5+3)*(p*q)^3:=(Nat.le_add_right _ _).trans hRet
    have hPoly:r^5+3 ≤ (r^2+64)*r^3:=by
      have J:0 < r^3:=pow_pos hr.pos _
      nlinarith only[J]
    have J:=Nat.mul_le_mul_left (m.primeFactors.card*(p*q)^3) hPoly
    have K:r^3*((p*q-r*(p+q-1))^2*(p*q)*r^3)≤
      r^3*(m.primeFactors.card*(r^2+64)*(p*q)^3):=by nlinarith only[I,J]
    exact Nat.le_of_mul_le_mul_left K (pow_pos hr.pos _)
  exact ⟨⟨hj,hd,hR,hr24,p,q,m,B,hp,hq,hrp,hpq,hp6,hq6,hm,hcp,hcq,hU,hE,
    hB,hB12,by omega,hBd,hNear,hp3r,hBM,hLo,hClose,hL,hHi,hMod,hK,hDef⟩,
    ⟨hj,hd,hR,p,q,m,B,hW',hB,hBM,hQuarterGap,hQuarterGap',hRatio,hGapLower⟩⟩

end Pair78

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R98
open scoped BigOperators ArithmeticFunction.sigma
open ArithmeticFunction

/-- All configurations outside the ordered two-square sector at base at least 4096. -/
def H1 : Prop :=
  ∀ u r s j d : ℕ, Odd u → 1 < u → 
    r.Prime → s.Prime → r ≠ s → r % 4 = 3 → s % 8 = 3 → 
    1 ≤ j → d % 4 = 1 → u + 6 = r ^ (2 * j) * s ^ d → 
    (u + 6).totient = u.totient + 12 → 
    σ 1 (u + 6) = σ 1 u + 4 → 
    3 ≤ (u.primeFactors.filter fun q => Odd (u.factorization q)).card → 
    ¬Pair78.BroadSector158 u r j d → False

/-- The broad ordered two-square sector with sharp defect, explicit
congruences, exact gcd structure and a strict quarter-gap witness.
Every surviving broad witness satisfies the strict close refinements. -/
def H2 : Prop :=
  ∀ u r s j d : ℕ, Odd u → 1 < u → 
    r.Prime → s.Prime → r ≠ s → r % 4 = 3 → s % 8 = 3 → 
    1 ≤ j → d % 4 = 1 → u + 6 = r ^ (2 * j) * s ^ d → 
    (u + 6).totient = u.totient + 12 → 
    σ 1 (u + 6) = σ 1 u + 4 → 
    3 ≤ (u.primeFactors.filter fun q => Odd (u.factorization q)).card → 
    Pair78.BroadRefined164 u r s j d →
    Pair78.RefinedSector156 u r s j d → Pair78.NarrowSector168 u r j d → False

theorem main : H1 → H2 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1.H2 := by
  intro general close u r s j d hu hu1 hr hs hrs hr4 hs8 hj hd hab hphi hsig hc
  by_cases h:Pair78.BroadSector158 u r j d
  · have H:=Pair78.refine_broad164 hu hr hs hrs hr4 hs8 hab hphi hsig hc h
    obtain ⟨HClose,HNarrow⟩:=Pair78.broad_close_narrow169 hr hr4 hab H
    exact close u r s j d hu hu1 hr hs hrs hr4 hs8 hj hd hab hphi hsig hc H
      (Pair78.refine_close156 (by omega) hr hs hrs hab hphi hsig hc HClose) HNarrow
  · exact general u r s j d hu hu1 hr hs hrs hr4 hs8 hj hd hab hphi hsig hc h

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R98

