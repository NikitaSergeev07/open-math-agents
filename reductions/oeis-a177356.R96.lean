import OMAStatements.S_oeis_a177356
/-
A177356: finite long-lag certificates and repunit-aligned boundary returns.
For every integer base b > 1, any nonzero orbit with lag-p quotient overlap
of m+p positions (with no m >= p requirement) satisfies b^m <= 2*(N+m+2*p), N the
starting modulus at that block. An elementary finite integer proof uses
exponentially expanding second differences, a cyclic first difference
and pigeonhole. Nonprimitive periods shorten without dropping any of
the observed digits. Compare Dearden and Metzger, Running modulus
recursions (JIS 2010), for the classical eventual periodicity obstruction,
and Henry He (aiXiv:2612.06491) for stronger binary overlap bounds.
The finite all-base argument is independent of the checkpoint approach;
no priority claim for the classical eventual periodicity or binary result.
New: arbitrary periods including p>m, and rational affine strips.
If Q*x_i-S*i lies in any interval of width W throughout the
observed block, lag-p overlap of m+p digits implies Q*b^m<=2W
for a positive orbit, for every positive integer scale Q.
R229 rules out finite normalized limit alphabets, not only a
single normalized limit. A finite set of real labels in [0,1]
has a positive separation margin between nonzero transition
defects. Sufficiently small uniform approximation forces the
actual quotient digit to equal b*label_i-label_(i+1).
This finite exact label transition is deterministic except for
a choice of endpoints 0 and 1, each absorbing. Its digit sequence
is therefore eventually periodic, contradicting positive survival
by the earlier lag exclusion (Dearden-Metzger periodicity).
This result imposes no rationality assumption on the finite labels.
Compactness then proves that a surviving normalized orbit has
infinitely many distinct real accumulation points.
The full conjecture remains open.
The earlier greedy-inversion reduction is retained and extended. The precise
late-layer return has an offset independent of the boundary index, and
no crossing gap index satisfies b | (l+2). In binary the offset is 2.
One step per digit returns the maximal feasible word and the exact slack.
At aligned thresholds the slack is precisely the geometric boundary deficit;
both the endpoint set and its multiplicities follow without a binary search
or a second code evaluation. Earlier grid/crossing machinery is rederived
as a prerequisite, not a novelty claim. Credit @Gonhog-Creator #305034 and
Henry He, aiXiv:2612.06491 for related work. Universal termination remains open.
Source https://oeis.org/A177356
 R232: arbitrary three same-digit windows, at positive offsets p<r
with gcd(p,r)=1, have synchronized differences D,E. The determinant
rD-pE multiplies by b, so b^m>2H² forces exact collinearity for
H=n+a+r+m. Bezout gives integer slope D0/p. Negative slopes and
slopes above one contradict exponential difference growth; slope
zero forces zero via a weighted difference, and slope one is ruled
out by the complementary state recurrence with correction +b.
The generalization permits gcd(p,r) dividing b^t. After t common
digits Bezout and the synchronized difference recurrence make the
slope integral. A virtual state at offset 1 is the convex integer
interpolation of the two outer states, has the same quotient digits,
and permits the coprime criterion on the remaining m digits.
This forces the actual first window to be zero at time t.
This does not require the windows to overlap or a common period.
Related binary overlap and repeated-word results: Henry He,
Strict half-entropy and sparse reachability for the binary rumor
sequence, hexagon:2612.02935, 2026-12-16. No priority claim
beyond the specific formally verified certificate; the full rumor
conjecture remains open.
-/
namespace ExactMod165

end ExactMod165

namespace PrimeBlock153

open OMA.S_oeis_a177356 (rumorSeq)

private theorem zero_state (b M h:ℕ):rumorSeq b M 0 h=0:=by
  induction h with
  | zero=>rfl
  | succ h ih=>simp[rumorSeq,ih]

end PrimeBlock153
namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

private def reach (b M:ℕ) : ℕ→Finset ℕ
  | 0=>Finset.range M
  | h+1=>(reach b M h).image (fun x=>b*x%(M+h+1))

private theorem reach_eq (b M h:ℕ):
    reach b M h=(Finset.range M).image (fun x=>rumorSeq b M x h):=by
  induction h with
  | zero=>simp[reach,rumorSeq]
  | succ h ih=>
    rw[reach,ih,Finset.image_image]
    congr 1
    funext x
    change b*rumorSeq b M x h%(M+h+1)=b*rumorSeq b M x h%(h+1+M)
    rw[show M+h+1=h+1+M by omega]

private theorem shifted155 (b n z0 off k:ℕ):
    rumorSeq b (n+off) (rumorSeq b n z0 off) k=rumorSeq b n z0 (off+k):=by
  induction k with
  | zero=>simp[rumorSeq]
  | succ k ih=>
    rw[show off+(k+1)=off+k+1 by omega,rumorSeq,rumorSeq,ih]
    congr 1
    omega

end PrimeImage155
namespace PrimeImage155

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

private def wordCode (b:ℕ):ℕ→ℕ→ℕ
  | 0,_=>0
  | k+1,a=>wordCode b k (a%b^k)+(a/b^k)*(k+1)*b^k

private theorem res_add_digit (b k q a:ℕ) (hb:0<b) (ha:a < b^k):
    wordCode b (k+1) (q*b^k+a)=wordCode b k a+q*(k+1)*b^k := by
  rw[wordCode,Nat.mul_comm q (b^k),Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt ha]
  rw[Nat.mul_add_div (pow_pos hb k),Nat.div_eq_of_lt ha,add_zero]

private theorem shifted_one157 (b M x k:ℕ):
    rumorSeq b (M+1) (b*x%(M+1)) k=rumorSeq b M x (1+k) := by
  have E:=shifted155 b M x 1 k
  simpa only[rumorSeq,zero_add,add_comm 1 M] using E

theorem word_upper157 (b M x k:ℕ) (hb:1 < b) (hM:0 < M) (hx:x < M) :
    ∃ a<b^k, rumorSeq b M x (k+1)=
      (b^(k+1)*x+b*wordCode b k a)%(M+k+1) := by
  induction k generalizing M x with
  | zero=>refine ⟨0,by simp,?_⟩;simp[rumorSeq,wordCode,add_comm 1 M]
  | succ k ih=>
    let y:=b*x%(M+1)
    let q:=b*x/(M+1)
    have hy:y < M+1:=Nat.mod_lt _ (by omega)
    have hq:q < b:=by
      apply (Nat.div_lt_iff_lt_mul (by omega:0 < M+1)).mpr
      exact Nat.mul_lt_mul_of_pos_left (by omega:x < M+1) (by omega)
    obtain ⟨a,ha,hA⟩:=ih (M+1) y (by omega) hy
    let a':=q*b^k+a
    have hA':a' < b^(k+1):=by
      have H:=Nat.mul_le_mul_right (b^k) (show q+1 ≤ b by omega)
      dsimp[a'];rw[pow_succ];nlinarith only[H,ha]
    refine ⟨a',hA',?_⟩
    have hC:=res_add_digit b k q a (by omega) ha
    change wordCode b (k+1) a'=wordCode b k a+q*(k+1)*b^k at hC
    have hDy:y+(M+1)*q=b*x:=Nat.mod_add_div _ _
    have hPow:=congrArg (fun z:ℕ=>b^(k+1)*z) hDy
    have hShift:=shifted_one157 b M x (k+1)
    change rumorSeq b (M+1) y (k+1)=rumorSeq b M x (1+(k+1)) at hShift
    rw[show k+1+1=1+(k+1) by omega,←hShift,hA,hC]
    have H:(M+1)+k+1=M+(k+1)+1:=by omega
    rw[H]
    let F:=M+(k+1)+1
    have E:b^(k+1)*y+b*wordCode b k a+(b^(k+1)*q)*F =
        b^(k+1+1)*x+b*(wordCode b k a+q*(k+1)*b^k):=by
      dsimp[F]
      rw[pow_succ b (k+1)] 
      have P:b^(k+1)=b^k*b:=pow_succ b k
      
      nlinarith only[hPow,P,congrArg (fun z:ℕ=>z*q*(k+1)) P]
    rw[show 1+(k+1)=k+1+1 by omega,←E]
    change (b^(k+1)*y+b*wordCode b k a)%F=(b^(k+1)*y+b*wordCode b k a+(b^(k+1)*q)*F)%F
    rw[mul_comm (b^(k+1)*q) F,Nat.add_mul_mod_self_left]

theorem coupled157 (b h K H:ℕ) (hb:1 < b) (hh:0 < h) (hK:h ≤ K)
    (hH:H=b^(h+1)*K) (k:ℕ) (hk:0 < k) (i a l e:ℕ)
    (hi:i+k=h) (ha:a < b^(k-1)) (hl:l < K) (he:e+h ≤ h*b^i):
    rumorSeq b (H-k) (b^(i+2)*K*a+b^(i+1)*l+e) k =
      (b^(h+1)*l+b^k*e+b*wordCode b (k-1) a)%H := by
  have hHbig:h < H:=by
    have hP:2 ≤ b^(h+1):=by
      have I:=Nat.pow_le_pow_right (by omega:0 < b) (show 1 ≤ h+1 by omega)
      exact (show 2 ≤ b by omega).trans (by simpa only[pow_one] using I)
    have E:=Nat.mul_le_mul_right K hP
    rw[hH]
    omega
  induction k generalizing i a e with
  | zero=>omega
  | succ k ih=>
    by_cases hz:k=0
    · subst k
      have hA:a=0:=by simpa using ha
      subst a
      have hI:i+1=h:=by omega
      simp only[Nat.succ_eq_add_one,Nat.zero_add,rumorSeq,zero_mul,zero_add,pow_one,
        Nat.add_sub_cancel,wordCode,Nat.sub_self,mul_zero,add_zero] at *
      rw[show 1+(H-1)=H by omega,←hI,pow_succ b (i+1)]
      ring_nf
    have hk0:0 < k:=by omega
    let P:=b^(k-1)
    let q:=a/P
    let a':=a%P
    let e':=b*e+q*k
    have hP:0 < P:=pow_pos (by omega) _
    have hA':a' < P:=Nat.mod_lt _ hP
    have hA: a=P*q+a':=by
      have E:=Nat.mod_add_div a P
      dsimp[q,a'];omega
    have hq:q < b:=by
      apply (Nat.div_lt_iff_lt_mul hP).mpr
      change a<b*P
      rw[show b*P=b^k by dsimp[P];rw[←pow_succ',show k-1+1=k by omega]]
      simpa using ha
    have hI:i+1+k=h:=by omega
    have hQ: q*k ≤ (b-1)*h:=Nat.mul_le_mul (by omega) (by omega)
    have hE1:=Nat.mul_le_mul_left b he
    have hE2:e'+h ≤ h*b^(i+1):=by
      dsimp[e'];rw[pow_succ b i]
      have hB:b-1+1=b:=Nat.sub_add_cancel (by omega)
      have hB':=(congrArg (fun x:ℕ=>x*h) hB)
      nlinarith only[hE1,hQ,hB']
    have hHP:b^(i+3)*K*P=H:=by
      dsimp[P];rw[hH, mul_comm (b^(i+3)*K) (b^(k-1)),←mul_assoc,←pow_add]
      congr 2
      omega
    have hY1:=Nat.mul_le_mul_left (b^(i+3)*K) (show a'+1 ≤ P by omega)
    have hY2:b^(i+3)*K*(a'+1) ≤ H:=hY1.trans_eq hHP
    have hL1:=Nat.mul_lt_mul_of_pos_left hl (pow_pos (by omega:0 < b) (i+2))
    have hErr:e'+k ≤ b^(i+2)*K:=by
      have J:=Nat.mul_le_mul_right (b^(i+1)) hK
      have L:b^(i+1)*K ≤ b^(i+2)*K:=by
        calc
          b^(i+1)*K ≤ b*(b^(i+1)*K):=by
            simpa only[one_mul] using Nat.mul_le_mul_right (b^(i+1)*K) (show 1 ≤ b by omega)
          _=b^(i+2)*K:=by
            rw[show i+2=i+1+1 by omega,pow_succ b (i+1)]
            ring
      have J':h*b^(i+1)≤b^(i+1)*K:=by simpa only[mul_comm K (b^(i+1))] using J
      exact (show e'+k ≤ h*b^(i+1) by omega).trans (J'.trans L)
    have h2:2*b^(i+2)*K ≤ b^(i+3)*K:=by
      calc
        2*b^(i+2)*K ≤ b*(b^(i+2)*K):=by
          rw[mul_assoc]
          exact Nat.mul_le_mul_right _ (show 2 ≤ b by omega)
        _=b^(i+3)*K:=by rw[show i+3=i+2+1 by omega,pow_succ b (i+2)];ring
    have hBound:b^(i+3)*K*a'+b^(i+2)*l+e' < H-k:=by
      have J:b^(i+3)*K*a'+b^(i+2)*l+e'+k < H:=by nlinarith only[hY2,hL1,hErr,h2]
      omega
    have hStepEq:b*(b^(i+2)*K*a+b^(i+1)*l+e)=
        q*(H-k)+(b^(i+3)*K*a'+b^(i+2)*l+e'):=by
      have pow1:b^(i+2)=b^(i+1)*b:=by rw[show i+2=i+1+1 by omega,pow_succ]
      have pow2:b^(i+3)=b^(i+2)*b:=by rw[show i+3=i+2+1 by omega,pow_succ]
      have hStepBase:b*(b^(i+2)*K*a+b^(i+1)*l+e)=
          b^(i+3)*K*a+b^(i+2)*l+b*e:=by rw[pow2,pow1];ring
      have hSplit:b^(i+3)*K*a=b^(i+3)*K*a'+H*q:=by
        calc
          b^(i+3)*K*a=b^(i+3)*K*a'+(b^(i+3)*K*P)*q:=by rw[hA];ring
          _=_:=by rw[hHP]
      have hSub:H-k+k=H:=Nat.sub_add_cancel (by omega)
      have hSubQ:=congrArg (fun z:ℕ=>q*z) hSub
      rw[hStepBase,hSplit]
      dsimp[e']
      nlinarith only[hSubQ]
    have hStep:b*(b^(i+2)*K*a+b^(i+1)*l+e)%(H-(k+1)+1)=
        b^(i+3)*K*a'+b^(i+2)*l+e':=by
      rw[show H-(k+1)+1=H-k by omega,hStepEq,
        Nat.mul_comm q (H-k),Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hBound]
    have hShift:=shifted_one157 b (H-(k+1)) (b^(i+2)*K*a+b^(i+1)*l+e) k
    rw[show H-(k+1)+1=H-k by omega] at hShift
    
    have hShift':rumorSeq b (H-k) (b^(i+3)*K*a'+b^(i+2)*l+e') k=
        rumorSeq b (H-(k+1)) (b^(i+2)*K*a+b^(i+1)*l+e) (k+1):=by
      have E:=shifted_one157 b (H-(k+1)) (b^(i+2)*K*a+b^(i+1)*l+e) k
      rw[hStep,show H-(k+1)+1=H-k by omega,show 1+k=k+1 by omega] at E
      exact E
    have hCode:wordCode b ((k+1)-1) a=wordCode b (k-1) a'+q*k*b^(k-1):=by
      rw[show (k+1)-1=k by omega,show k=k-1+1 by omega,wordCode]
      dsimp[a',q,P]
    rw[←hShift']
    have hRec:=ih hk0 (i+1) a' e' hI hA' hE2
    
    rw[show i+1+2=i+3 by omega,show i+1+1=i+2 by omega] at hRec
    rw[hRec,hCode]
    congr 1
    dsimp[e']
    rw[pow_succ b k,show b^k=b^(k-1)*b by rw[←pow_succ,show k-1+1=k by omega]]
    ring

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

private def wordResidues (b h:ℕ):Finset ℕ:=
    (Finset.range (b^(h-1))).image (fun a=>wordCode b (h-1) a % b^h)

private def terminalGrid (b h K:ℕ):Finset ℕ:=
    ((Finset.range K).product (wordResidues b h)).image (fun z=>b*(b^h*z.1+z.2))

private theorem residue_bound157 (b h r:ℕ) (hb:0 < b) (hr:r∈wordResidues b h):
    r < b^h := by
  obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hr
  exact Nat.mod_lt _ (pow_pos hb _)

private theorem grid_from_word157 (b h K t a:ℕ)
    (hb:0 < b) (hK:0 < K) (ha:a < b^(h-1)):
    (b^(h+1)*t+b*wordCode b (h-1) a)%(b^(h+1)*K)∈terminalGrid b h K := by
  let P:=b^h
  let c:=wordCode b (h-1) a
  let z:=(P*t+c)%(P*K)
  let j:=z/P
  let r:=z%P
  have hP:0 < P:=pow_pos hb _
  have hZ:z < P*K:=Nat.mod_lt _ (Nat.mul_pos hP hK)
  have hJ:j < K:=by
    apply (Nat.div_lt_iff_lt_mul hP).mpr
    simpa only[mul_comm K P] using hZ
  have hR:r=c%P:=by
    dsimp[r,z]
    rw[Nat.mod_mod_of_dvd _ (dvd_mul_right P K),Nat.mul_add_mod_self_left]
  have hrMem:r∈wordResidues b h:=by
    apply Finset.mem_image.mpr
    exact ⟨a,Finset.mem_range.mpr ha,hR.symm⟩
  have hZeq:P*j+r=z:=by
    have H:=Nat.mod_add_div z P
    dsimp[j,r];omega
  have hPow:b^(h+1)=b*P:=by dsimp[P];rw[pow_succ']
  rw[hPow]
  change ((b*P)*t+b*c)%((b*P)*K)∈terminalGrid b h K
  rw[show b*P*t+b*c=b*(P*t+c) by ring,show b*P*K=b*(P*K) by ring,Nat.mul_mod_mul_left]
  change b*z∈terminalGrid b h K
  exact Finset.mem_image.mpr ⟨(j,r),Finset.mem_product.mpr ⟨Finset.mem_range.mpr hJ,hrMem⟩,
    by change b*(P*j+r)=b*z;rw[hZeq]⟩

private theorem lift_residue157 (P K c j:ℕ) (hP:0 < P) (hK:0 < K) (hj:j < K):
    ∃ l<K,(P*l+c)%(P*K)=P*j+c%P := by
  let d:=(c/P)%K
  let l:=if d≤j then j-d else j+K-d
  have hd:d < K:=Nat.mod_lt _ hK
  have hl:l < K:=by dsimp[l];split_ifs <;> omega
  have hL:(l+d)%K=j:=by
    dsimp[l];split_ifs with h
    · rw[show j-d+d=j by omega,Nat.mod_eq_of_lt hj]
    · rw[show j+K-d+d=j+K by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hj]
  have hL':(l+c/P)%K=j:=by
    rw[Nat.add_mod,Nat.mod_eq_of_lt hl]
    exact hL
  let v:=(l+c/P)/K
  have hV:K*v+j=l+c/P:=by
    have H:=Nat.mod_add_div (l+c/P) K
    rw[hL'] at H
    dsimp[v];omega
  have hC:P*(c/P)+c%P=c:=by
    have H:=Nat.mod_add_div c P
    omega
  have hR:c%P < P:=Nat.mod_lt _ hP
  have hB:P*j+c%P < P*K:=by
    have H:=Nat.mul_le_mul_right P (show j+1≤K by omega)
    nlinarith only[H,hR]
  refine ⟨l,hl,?_⟩
  have E:P*l+c=(P*K)*v+(P*j+c%P):=by
    have J:=congrArg (fun z:ℕ=>P*z) hV
    nlinarith only[J,hC]
  rw[E,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hB]

theorem actual_grid157 (b h K:ℕ) (hb:1 < b) (hh:0 < h) (hK:h ≤ K) :
    let H:=b^(h+1)*K
    (Finset.range ((H-h)/b)).image (fun t=>rumorSeq b (H-h) (b*t) h)=
      terminalGrid b h K := by

  let H:=b^(h+1)*K
  have hK0:0 < K:=by omega
  have hP:0 < b^h:=pow_pos (by omega) _
  have hHbig:h < H:=by
    have I:=Nat.pow_le_pow_right (by omega:0 < b) (show 1 ≤ h+1 by omega)
    have J:2 ≤ b^(h+1):=(show 2≤b by omega).trans (by simpa only[pow_one] using I)
    have E:=Nat.mul_le_mul_right K J
    dsimp[H];omega
  change (Finset.range ((H-h)/b)).image (fun t=>rumorSeq b (H-h) (b*t) h)=terminalGrid b h K
  ext z
  constructor
  · intro hz
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hz
    have ht':t < (H-h)/b:=Finset.mem_range.mp ht
    have hx:b*t < H-h:=by
      have J:=Nat.mul_lt_mul_of_pos_left ht' (by omega:0 < b)
      have V:=Nat.div_mul_le_self (H-h) b
      nlinarith only[J,V]
    obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (show h≠0 by omega)
    obtain ⟨a,ha,hA⟩:=word_upper157 b (H-h) (b*t) k hb (by omega) hx
    have hF:(H-h)+k+1=H:=by omega
    rw[hF,show k+1=h by omega] at hA
    rw[hA]
    have hCode:k=h-1:=by omega
    rw[hCode,show b^h*(b*t)=b^(h+1)*t by rw[pow_succ];ring]
    exact grid_from_word157 b h K t a (by omega) hK0 (by simpa only[←hCode] using ha)
  · intro hz
    obtain ⟨⟨j,r⟩,hj,rfl⟩:=Finset.mem_image.mp hz
    have hj':j<K:=Finset.mem_range.mp (Finset.mem_product.mp hj).1
    obtain ⟨a,ha,hR⟩:=Finset.mem_image.mp (Finset.mem_product.mp hj).2
    have ha':a<b^(h-1):=Finset.mem_range.mp ha
    obtain ⟨l,hl,hL⟩:=lift_residue157 (b^h) K (wordCode b (h-1) a) j hP hK0 hj'
    let t:=a*b*K+l
    have hA:=Nat.mul_le_mul_left (b^2*K) (show a+1≤b^(h-1) by omega)
    have hPow:b^2*K*b^(h-1)=H:=by
      dsimp[H];rw[mul_right_comm,←pow_add,show 2+(h-1)=h+1 by omega]
    have hA':b^2*K*(a+1)≤H:=hA.trans_eq hPow
    have hL1:=Nat.mul_lt_mul_of_pos_left hl (by omega:0<b)
    have hL2:b*K+K≤b^2*K:=by
      have I:b+1≤b^2:=by
        have J:=Nat.mul_le_mul_right b (show 2≤b by omega)
        nlinarith only[J,hb]
      nlinarith only[Nat.mul_le_mul_right K I]
    have hMargin:b*t+h+b≤H:=by
      have hl' : l+1≤K:=by omega
      have E:=Nat.mul_le_mul_left b hl'
      dsimp[t]
      nlinarith only[hA',hL2,E,hK]
    have ht:t<(H-h)/b:=by
      
      have J:b*(t+1)≤H-h:=by
        have E:H-h+h=H:=Nat.sub_add_cancel (by omega)
        nlinarith only[E,hMargin]
      have I: t+1≤(H-h)/b:=(Nat.le_div_iff_mul_le (by omega:0<b)).mpr (by nlinarith only[J])
      omega
    have hC:=coupled157 b h K H hb hh hK rfl h hh 0 a l 0 (by omega) ha' hl (by simp)
    simp only[zero_add,zero_mul,mul_zero,add_zero,pow_one] at hC
    
    have hCodeEq: (b^(h+1)*l+b*wordCode b (h-1) a)%H=b*(b^h*j+r):=by
      dsimp[H]
      rw[show b^(h+1)=b*b^h by rw[pow_succ']]
      rw[show b*b^h*l+b*wordCode b (h-1) a=b*(b^h*l+wordCode b (h-1) a) by ring,
        show b*b^h*K=b*(b^h*K) by ring,Nat.mul_mod_mul_left,hL,hR]
    rw[hCodeEq] at hC
    exact Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr ht,by
      dsimp[t]
      convert hC using 1 <;> ring⟩

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

private theorem reach_suffix157 (b M a h:ℕ):
    reach b M (a+h)=(reach b M a).image (fun x=>rumorSeq b (M+a) x h) := by
  induction h with
  | zero=>simp[rumorSeq]
  | succ h ih=>
    rw[show a+(h+1)=a+h+1 by omega,reach,ih,Finset.image_image]
    congr 1
    funext x
    change b*rumorSeq b (M+a) x h%(M+(a+h)+1)=
      b*rumorSeq b (M+a) x h%(h+1+(M+a))
    rw[show M+(a+h)+1=h+1+(M+a) by omega]

private theorem last_singular_subset157 (b U:ℕ) (hb:1 < b) (hU:b < U)
    (hd:b∣U):
    reach b (U-b) b⊆(Finset.range (U/b)).image (fun t=>b*t) := by
  let Q:=U/b
  have hQ:0 < Q:=Nat.div_pos (by omega) (by omega)
  have hEQ:b*Q=U:=Nat.mul_div_cancel' hd
  have E:reach b (U-b) b=(reach b (U-b) (b-1)).image (fun x=>b*x%U):=by
    calc
      reach b (U-b) b=reach b (U-b) (b-1+1):=by rw[Nat.sub_add_cancel (by omega:1≤b)]
      _=_:=by
        rw[reach]
        congr 1
        funext x
        rw[show (U-b)+(b-1)+1=U by omega]
  rw[E]
  intro z hz
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
  have E':b*x%U=b*(x%Q):=by rw[←hEQ,Nat.mul_mod_mul_left]
  rw[E']
  exact Finset.mem_image.mpr ⟨x%Q,Finset.mem_range.mpr (Nat.mod_lt _ hQ),rfl⟩

theorem aligned_image_subset157 (b h K:ℕ) (hb:1 < b) (hh:0 < h) (hK:h≤K)
    (hd:b∣h) (hU:b < b^(h+1)*K-h):
    let H:=b^(h+1)*K
    reach b (H-h-b) (b+h)⊆terminalGrid b h K := by
  let H:=b^(h+1)*K
  let U:=H-h
  have hDivH:b∣H:=by
    dsimp[H];rw[pow_succ'];exact dvd_mul_of_dvd_left (dvd_mul_right b (b^h)) K
  have hDivU:b∣U:=Nat.dvd_sub hDivH hd
  change b < U at hU
  change reach b (U-b) (b+h)⊆terminalGrid b h K
  rw[reach_suffix157,show U-b+b=U by omega]
  have S:=Finset.image_subset_image (f:=fun x=>rumorSeq b U x h)
    (last_singular_subset157 b U hb hU hDivU)
  rw[Finset.image_image] at S
  change _⊆(Finset.range (U/b)).image (fun t=>rumorSeq b U (b*t) h) at S
  exact S.trans (actual_grid157 b h K hb hh hK).le

private def positiveGrid157 (b h K:ℕ):Finset ℕ:=(terminalGrid b h K).erase 0

theorem grid_orbit157 (b n z0 h K:ℕ) (hb:1 < b) (hn:0 < n) (hh:0 < h) (hK:h≤K)
    (hd:b∣h) (hLate:n+h+b+1≤b^(h+1)*K):
    let H:=b^(h+1)*K
    let x:=rumorSeq b n z0 (H-n)
    x=0 ∨ x∈positiveGrid157 b h K := by
  let H:=b^(h+1)*K
  let off:=H-h-b-n
  let x:=rumorSeq b n z0 off
  let y:=rumorSeq b n z0 (H-n)
  change n+h+b+1≤H at hLate
  have ho:0 < off:=by dsimp[off];omega
  have hnOff:n+off=H-h-b:=by dsimp[off];omega
  have hT:off+(b+h)=H-n:=by dsimp[off];omega
  have hx:x < H-h-b:=by
    obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero (show off≠0 by omega)
    dsimp[x]
    rw[hj,rumorSeq]
    have E:=Nat.mod_lt (b*rumorSeq b n z0 j) (show 0<j+1+n by omega)
    omega
  have hY:rumorSeq b (H-h-b) x (b+h)=y:=by
    rw[←hnOff]
    dsimp[x,y]
    rw[shifted155,hT]
  have hMem:y∈reach b (H-h-b) (b+h):=by
    rw[reach_eq]
    exact Finset.mem_image.mpr ⟨x,Finset.mem_range.mpr hx,hY⟩
  have hU:b < H-h:=by omega
  have hGrid:=aligned_image_subset157 b h K hb hh hK hd hU hMem
  change y=0 ∨ y∈positiveGrid157 b h K
  by_cases hz:y=0
  · exact Or.inl hz
  · exact Or.inr (Finset.mem_erase.mpr ⟨hz,hGrid⟩)

theorem grid_terminate157 (b n z0 h K:ℕ) (hb:1 < b) (hn:0 < n) (hh:0 < h)
    (hK:h≤K) (hd:b∣h) (hLate:n+h+b+1≤b^(h+1)*K)
    (hTarget:∀ t∈positiveGrid157 b h K,∃ k,rumorSeq b (b^(h+1)*K) t k=0):
    ∃ k,rumorSeq b n z0 k=0 := by
  let H:=b^(h+1)*K
  rcases grid_orbit157 b n z0 h K hb hn hh hK hd hLate with h|h
  · exact ⟨H-n,h⟩
  · obtain ⟨k,hk⟩:=hTarget _ h
    have Q:=shifted155 b n z0 (H-n) k
    rw[show n+(H-n)=H by dsimp[H];omega] at Q
    exact ⟨H-n+k,Q.symm.trans hk⟩

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

private def wordFiber157 (b h r:ℕ):Finset ℕ:=
    (Finset.range (b^(h-1))).filter (fun a=>wordCode b (h-1) a%b^h=r)

private def actualFiber157 (b h K y:ℕ):Finset ℕ:=
    let H:=b^(h+1)*K
    (Finset.range ((H-h) / b)).filter (fun t=>rumorSeq b (H-h) (b*t) h=y)

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

private def prefixWord159 (b:ℕ):ℕ→ℕ→ℕ→ℕ
  | 0, _, _ => 0
  | k+1, M, x => (b*x/(M+1))*b^k+prefixWord159 b k (M+1) (b*x%(M+1))

private theorem prefix_exact159 (b M x k:ℕ) (hb:1  <  b) (hx:x  <  M):
    let a:=prefixWord159 b k M x
    a  <  b^k ∧ rumorSeq b M x k  <  M+k ∧
      rumorSeq b M x k+(M+k+1)*a=b^k*x+wordCode b k a := by
  induction k generalizing M x with
  | zero => simp[prefixWord159,rumorSeq,wordCode,hx]
  | succ k ih => 
    let q:=b*x/(M+1)
    let y:=b*x%(M+1)
    let a:=prefixWord159 b k (M+1) y
    have hy:y  <  M+1:=Nat.mod_lt _ (by omega)
    have hq:q  <  b:=by
      apply (Nat.div_lt_iff_lt_mul (by omega:0  <  M+1)).mpr
      exact Nat.mul_lt_mul_of_pos_left (by omega:x  <  M+1) (by omega)
    obtain ⟨ha,hY,hE⟩:=ih (M+1) y hy
    change a  <  b^k at ha
    change rumorSeq b (M+1) y k+(M+1+k+1)*a=b^k*y+wordCode b k a at hE
    let A:=q*b^k+a
    have hA:A  <  b^(k+1):=by
      have H:=Nat.mul_le_mul_right (b^k) (show q+1 ≤ b by omega)
      dsimp[A];rw[pow_succ];nlinarith only[H,ha]
    have hShift:=shifted_one157 b M x k
    change rumorSeq b (M+1) y k=rumorSeq b M x (1+k) at hShift
    rw[show 1+k=k+1 by omega] at hShift
    have hC:=res_add_digit b k q a (by omega) ha
    change wordCode b (k+1) A=wordCode b k a+q*(k+1)*b^k at hC
    have hDy:y+(M+1)*q=b*x:=Nat.mod_add_div _ _
    have hPow:=congrArg (fun z:ℕ=>b^k*z) hDy
    change A  <  b^(k+1) ∧ rumorSeq b M x (k+1)  <  M+(k+1) ∧
      rumorSeq b M x (k+1)+(M+(k+1)+1)*A=b^(k+1)*x+wordCode b (k+1) A
    refine ⟨hA,?_,?_⟩
    · rw[←hShift];omega
    · rw[←hShift,hC,pow_succ]
      dsimp[A]
      nlinarith only[hE,hPow]

private theorem remainder_eq159 (P K t t' c:ℕ) (hP:0  <  P) (hK:0  <  K)
    (h:(P*t+c)%(P*K)=(P*t'+c)%(P*K)) : t%K=t'%K := by
  have h1:=Nat.mod_add_div (P*t+c) (P*K)
  have h2:=Nat.mod_add_div (P*t'+c) (P*K)
  rw[h] at h1
  have E:P*(t+K*((P*t'+c)/(P*K)))=P*(t'+K*((P*t+c)/(P*K))) := by
    nlinarith only[h1,h2]
  have E':t+K*((P*t'+c)/(P*K))=t'+K*((P*t+c)/(P*K)):=Nat.eq_of_mul_eq_mul_left hP E
  have J:=congrArg (fun z:ℕ=>z%K) E'
  simpa only[Nat.add_mul_mod_self_left] using J

private theorem aligned_prefix159 (b h K t:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K)
    (ht:t  <  (b^(h+1)*K-h)/b):
    let H:=b^(h+1)*K
    let M:=H-h
    let P:=b^h
    let a:=prefixWord159 b (h-1) M (b*t)
    let z:=rumorSeq b M (b*t) (h-1)
    a  <  b^(h-1) ∧ z  <  H-1 ∧ z+H*a=P*t+wordCode b (h-1) a ∧
      rumorSeq b M (b*t) h=b*((P*t+wordCode b (h-1) a)%(P*K)) := by
  let H:=b^(h+1)*K
  let M:=H-h
  let P:=b^h
  let a:=prefixWord159 b (h-1) M (b*t)
  let z:=rumorSeq b M (b*t) (h-1)
  have hX:b*t  <  M:=by
    have J:=Nat.mul_lt_mul_of_pos_left ht (by omega:0  <  b)
    have V:=Nat.div_mul_le_self (H-h) b
    dsimp[M];nlinarith only[J,V]
  have hH:h  <  H:=by dsimp[M] at hX;omega
  have hM:M+(h-1)=H-1:=by dsimp[M];omega
  obtain ⟨ha,hz,hE⟩:=prefix_exact159 b M (b*t) (h-1) hb hX
  change a  <  b^(h-1) at ha
  change z  <  M+(h-1) at hz
  change z+(M+(h-1)+1)*a=b^(h-1)*(b*t)+wordCode b (h-1) a at hE
  rw[hM,show H-1+1=H by omega,show b^(h-1)*(b*t)=P*t by dsimp[P];rw[show b^h=b^(h-1)*b by rw[←pow_succ,show h-1+1=h by omega]];ring] at hE
  refine ⟨ha,by simpa only[hM] using hz,hE,?_⟩
  have hF:rumorSeq b M (b*t) h=b*z%H:=by
    rw[show h=h-1+1 by omega,rumorSeq]
    change b*z%((h-1)+1+M)=b*z%H
    congr 1;dsimp[M];omega
  have hG:=congrArg (fun v:ℕ=>v%H) hE
  rw[Nat.add_mul_mod_self_left] at hG
  rw[hF]
  have hG':(P*t+wordCode b (h-1) a)%H=z%H:=hG.symm
  have E:b*z%H=b*(z%(P*K)):=by
    dsimp[H,P];rw[pow_succ',show b*b^h*K=b*(b^h*K) by ring,Nat.mul_mod_mul_left]
  rw[E]
  congr 1
  have hhD:P*K∣H:=by dsimp[H,P];rw[pow_succ'];exact ⟨b,by ring⟩
  have J:=congrArg (fun v:ℕ=>v%(P*K)) hE
  rw[show H*a=(P*K)*(b*a) by dsimp[H,P];rw[pow_succ'];ring,Nat.add_mul_mod_self_left] at J
  exact J

private theorem aligned_word_mem159 (b h K j r t:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K)
    (hj:j < K) (hr:r  <  b^h) (ht:t ∈ actualFiber157 b h K (b*(b^h*j+r))):
    prefixWord159 b (h-1) (b^(h+1)*K-h) (b*t) ∈ wordFiber157 b h r := by
  have ht':t  <  (b^(h+1)*K-h)/b:=Finset.mem_range.mp (Finset.mem_filter.mp ht).1
  have hY:rumorSeq b (b^(h+1)*K-h) (b*t) h=b*(b^h*j+r):=(Finset.mem_filter.mp ht).2
  obtain ⟨ha,_,_,hF⟩:=aligned_prefix159 b h K t hb hh hK ht'
  let a:=prefixWord159 b (h-1) (b^(h+1)*K-h) (b*t)
  change a  <  b^(h-1) at ha
  change rumorSeq b (b^(h+1)*K-h) (b*t) h=b*((b^h*t+wordCode b (h-1) a)%(b^h*K)) at hF
  rw[hY] at hF
  have E:=Nat.eq_of_mul_eq_mul_left (show 0  <  b by omega) hF
  have J:=congrArg (fun z:ℕ=>z%b^h) E
  rw[Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hr,Nat.mod_mod_of_dvd _ (dvd_mul_right (b^h) K),Nat.mul_add_mod_self_left] at J
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha,J.symm⟩

private def fiberCoord159 (b h K t:ℕ):ℕ×ℕ:=
  ((t/K)%b,prefixWord159 b (h-1) (b^(h+1)*K-h) (b*t))

private theorem fiber_coord_mem159 (b h K j r t:ℕ)
    (hb:1 < b) (hh:0 < h) (hK:h≤K) (hj:j<K) (hr:r < b^h)
    (ht:t∈actualFiber157 b h K (b*(b^h*j+r))):
    fiberCoord159 b h K t∈(Finset.range b).product (wordFiber157 b h r) := by
  refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt (t/K) (by omega:0 < b)),?_⟩
  exact aligned_word_mem159 b h K j r t hb hh hK hj hr ht

private theorem fiber_coord_inj159 (b h K j r:ℕ)
    (hb:1 < b) (hh:0 < h) (hK:h≤K):
    Set.InjOn (fiberCoord159 b h K) (↑(actualFiber157 b h K (b*(b^h*j+r)))) := by
  classical
  let H:=b^(h+1)*K
  let P:=b^h
  let M:=H-h
  let A:=fun t=>prefixWord159 b (h-1) M (b*t)
  let f:=fun t:ℕ => ((t/K)%b,A t)
  have hK0:0 < K:=by omega
  have hP:0 < P:=pow_pos (by omega) _
  change Set.InjOn f (↑(actualFiber157 b h K (b*(P*j+r))))
  intro t ht u hu hEq
  have ht0:t ∈ actualFiber157 b h K (b*(P*j+r)):=ht
  have hu0:u ∈ actualFiber157 b h K (b*(P*j+r)):=hu
  have ht':t  <  M/b:=Finset.mem_range.mp (Finset.mem_filter.mp ht0).1
  have hu':u  <  M/b:=Finset.mem_range.mp (Finset.mem_filter.mp hu0).1
  have hYt:rumorSeq b M (b*t) h=b*(P*j+r):=(Finset.mem_filter.mp ht0).2
  have hYu:rumorSeq b M (b*u) h=b*(P*j+r):=(Finset.mem_filter.mp hu0).2
  obtain ⟨_,hzt,hEt,hFt⟩:=aligned_prefix159 b h K t hb hh hK ht'
  obtain ⟨_,hzu,hEu,hFu⟩:=aligned_prefix159 b h K u hb hh hK hu'
  change rumorSeq b M (b*t) (h-1) < H-1 at hzt
  change rumorSeq b M (b*u) (h-1) < H-1 at hzu
  change rumorSeq b M (b*t) (h-1)+H*(A t)=P*t+wordCode b (h-1) (A t) at hEt
  change rumorSeq b M (b*u) (h-1)+H*(A u)=P*u+wordCode b (h-1) (A u) at hEu
  change rumorSeq b M (b*t) h=b*((P*t+wordCode b (h-1) (A t))%(P*K)) at hFt
  change rumorSeq b M (b*u) h=b*((P*u+wordCode b (h-1) (A u))%(P*K)) at hFu
  have hA:A t=A u:=congrArg Prod.snd hEq
  have hD:(t/K)%b=(u/K)%b:=congrArg Prod.fst hEq
  rw[hA] at hEt hFt
  have hF: (P*t+wordCode b (h-1) (A u))%(P*K)=(P*u+wordCode b (h-1) (A u))%(P*K):=by
    apply Nat.eq_of_mul_eq_mul_left (show 0  <  b by omega)
    rw[←hFt,←hFu,hYt,hYu]
  have hRem:=remainder_eq159 P K t u (wordCode b (h-1) (A u)) hP hK0 hF
  have hRt:=Nat.mod_add_div t K
  have hRu:=Nat.mod_add_div u K
  have hQt:=Nat.mod_add_div (t/K) b
  have hQu:=Nat.mod_add_div (u/K) b
  rw[hRem] at hRt
  rw[hD] at hQt
  have Mt:=congrArg (fun z:ℕ=>K*z) hQt
  have Mu:=congrArg (fun z:ℕ=>K*z) hQu
  have hBalance:t+K*b*(u/K/b)=u+K*b*(t/K/b):=by
    nlinarith only[hRt,hRu,Mt,Mu]
  have hW:P*(b*K)=H:=by dsimp[P,H];rw[pow_succ];ring
  by_contra hn
  rcases lt_or_gt_of_ne hn with htu|hut
  · have hlt:t/K/b  <  u/K/b:=by
      by_contra hn
      have J:=Nat.mul_le_mul_left (K*b) (show u/K/b ≤ t/K/b by omega)
      omega
    have hDiff:t+b*K ≤ u:=by
      have J:=Nat.mul_le_mul_left (K*b) (show t/K/b+1 ≤ u/K/b by omega)
      nlinarith only[hBalance,J]
    have hMul:=Nat.mul_le_mul_left P hDiff
    have hzt':rumorSeq b M (b*t) (h-1) < H:=by omega
    have hzu':rumorSeq b M (b*u) (h-1) < H:=by omega
    nlinarith only[hEt,hEu,hzt',hzu',hMul,hW,Nat.zero_le (rumorSeq b M (b*t) (h-1)),Nat.zero_le (rumorSeq b M (b*u) (h-1))]
  · have hlt:u/K/b  <  t/K/b:=by
      by_contra hn
      have J:=Nat.mul_le_mul_left (K*b) (show t/K/b ≤ u/K/b by omega)
      omega
    have hDiff:u+b*K ≤ t:=by
      have J:=Nat.mul_le_mul_left (K*b) (show u/K/b+1 ≤ t/K/b by omega)
      nlinarith only[hBalance,J]
    have hMul:=Nat.mul_le_mul_left P hDiff
    have hzt':rumorSeq b M (b*t) (h-1) < H:=by omega
    have hzu':rumorSeq b M (b*u) (h-1) < H:=by omega
    nlinarith only[hEt,hEu,hzt',hzu',hMul,hW,Nat.zero_le (rumorSeq b M (b*t) (h-1)),Nat.zero_le (rumorSeq b M (b*u) (h-1))]

theorem actual_multiplicity_upper159 (b h K j r:ℕ)
    (hb:1 < b) (hh:0 < h) (hK:h≤K) (hj:j<K) (hr:r < b^h):
    (actualFiber157 b h K (b*(b^h*j+r))).card ≤ b*(wordFiber157 b h r).card := by
  classical
  have C:=Finset.card_le_card_of_injOn (fiberCoord159 b h K)
    (fun t ht=>fiber_coord_mem159 b h K j r t hb hh hK hj hr ht)
    (fiber_coord_inj159 b h K j r hb hh hK)
  change (actualFiber157 b h K (b*(b^h*j+r))).card ≤ ((Finset.range b) ×ˢ wordFiber157 b h r).card at C
  rw[Finset.card_product,Finset.card_range] at C
  exact C

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

private def fullCapacity159 (b h y:ℕ):ℕ:=b*(wordFiber157 b h ((y/b)%b^h)).card
private def gridDeficit159 (b h K y:ℕ):ℕ:=fullCapacity159 b h y-(actualFiber157 b h K y).card

private theorem word_fiber_sum159 (b h:ℕ):
    ∑ r ∈ wordResidues b h,(wordFiber157 b h r).card=b^(h-1) := by
  let S:=Finset.range (b^(h-1))
  let f:=fun a:ℕ=>wordCode b (h-1) a%b^h
  have E:=Finset.card_eq_sum_card_image f S
  simpa only[S,f,wordResidues,wordFiber157,Finset.card_range] using E.symm

private theorem full_capacity_sum159 (b h K:ℕ) (hb:0  <  b) (hh:0  <  h):
    ∑ y ∈ terminalGrid b h K,fullCapacity159 b h y=b^h*K := by
  let S:Finset (ℕ×ℕ):=(Finset.range K).product (wordResidues b h)
  let f:=fun z:ℕ×ℕ=>b*(b^h*z.1+z.2)
  have hInj:Set.InjOn f (↑S):=by
    intro z hz w hw hEq
    have E:b^h*z.1+z.2=b^h*w.1+w.2:=Nat.eq_of_mul_eq_mul_left hb hEq
    have hz2:=residue_bound157 b h z.2 hb (Finset.mem_product.mp hz).2
    have hw2:=residue_bound157 b h w.2 hb (Finset.mem_product.mp hw).2
    have h2:=congrArg (fun x:ℕ=>x%b^h) E
    rw[Nat.mul_add_mod_self_left,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hz2,Nat.mod_eq_of_lt hw2] at h2
    have h1:z.1=w.1:=Nat.eq_of_mul_eq_mul_left (pow_pos hb h) (by omega)
    exact Prod.ext h1 h2
  change ∑ y ∈ S.image f,fullCapacity159 b h y=b^h*K
  rw[Finset.sum_image hInj]
  have hFun:∀ z ∈ S,fullCapacity159 b h (f z)=b*(wordFiber157 b h z.2).card:=by
    intro z hz
    have hr:=residue_bound157 b h z.2 hb (Finset.mem_product.mp hz).2
    dsimp[fullCapacity159,f]
    rw[Nat.mul_div_cancel_left _ hb,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hr]
  rw[Finset.sum_congr rfl hFun]
  dsimp[S]
  rw[Finset.sum_product]
  simp only[←Finset.mul_sum,word_fiber_sum159,Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul]
  rw[show b^h=b^(h-1)*b by rw[←pow_succ,show h-1+1=h by omega]]
  ring

private theorem actual_capacity_sum159 (b h K:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K):
    ∑ y ∈ terminalGrid b h K,(actualFiber157 b h K y).card=(b^(h+1)*K-h)/b := by
  let H:=b^(h+1)*K
  let S:=Finset.range ((H-h)/b)
  let f:=fun t:ℕ=>rumorSeq b (H-h) (b*t) h
  have E:=Finset.card_eq_sum_card_image f S
  have E':(H-h)/b=∑ y ∈ S.image f,(actualFiber157 b h K y).card:=by
    simpa only[S,f,actualFiber157,H,Finset.card_range] using E
  have Q:S.image f=terminalGrid b h K:=actual_grid157 b h K hb hh hK
  rw[Q] at E'
  exact E'.symm

private theorem actual_le_full159 (b h K y:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K)
    (hy:y ∈ terminalGrid b h K):
    (actualFiber157 b h K y).card ≤ fullCapacity159 b h y := by
  obtain ⟨⟨j,r⟩,hj,rfl⟩:=Finset.mem_image.mp hy
  have hj':j < K:=Finset.mem_range.mp (Finset.mem_product.mp hj).1
  have hr:=residue_bound157 b h r (by omega:0  <  b) (Finset.mem_product.mp hj).2
  dsimp[fullCapacity159]
  rw[Nat.mul_div_cancel_left _ (by omega:0  <  b),Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hr]
  exact actual_multiplicity_upper159 b h K j r hb hh hK hj' hr

private theorem omitted_count159 (b h K:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K):
    b^h*K-(b^(h+1)*K-h)/b=(h+b-1)/b := by
  let P:=b^h*K
  let H:=b^(h+1)*K
  let q:=(H-h)/b
  let r:=(H-h)%b
  have hH:b*P=H:=by dsimp[H,P];rw[pow_succ'];ring
  have hBig:h ≤ H:=by
    have E:=Nat.mul_le_mul_right K (show 1 ≤ b^(h+1) from Nat.one_le_of_lt (pow_pos (show 0 < b by omega) _))
    dsimp[H];omega
  have hQ:q ≤ P:=by
    have J:q  <  P+1:=by
      apply (Nat.div_lt_iff_lt_mul (by omega:0  <  b)).mpr
      rw[←hH];nlinarith only[hBig,hb,show b*P-h≤b*P by omega]
    omega
  have hR:r  <  b:=Nat.mod_lt _ (by omega)
  have hEq:r+b*q=H-h:=Nat.mod_add_div _ _
  have D:b*(P-q)=h+r:=by
    have X:=congrArg (fun z:ℕ=>b*z) (Nat.sub_add_cancel hQ)
    have Y:H-h+h=H:=Nat.sub_add_cancel hBig
    nlinarith only[X,Y,hH,hEq]
  have hL:P-q ≤ (h+b-1)/b:=by
    apply (Nat.le_div_iff_mul_le (by omega:0  <  b)).mpr
    rw[mul_comm (P-q) b,D]
    omega
  have hU:(h+b-1)/b  <  P-q+1:=by
    apply (Nat.div_lt_iff_lt_mul (by omega:0  <  b)).mpr
    nlinarith only[D,show h+b-1  <  h+b by omega]
  change P-q=(h+b-1)/b
  omega

theorem total_deficit159 (b h K:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K):
    ∑ y ∈ terminalGrid b h K,gridDeficit159 b h K y=(h+b-1)/b := by
  unfold gridDeficit159
  rw[Finset.sum_tsub_distrib _ (fun y hy=>actual_le_full159 b h K y hb hh hK hy),
    full_capacity_sum159 b h K (by omega) hh,actual_capacity_sum159 b h K hb hh hK,
    omitted_count159 b h K hb hh hK]

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

private def digitSlice159 (b h K v:ℕ):Finset ℕ:=
  (Finset.range ((b^(h+1)*K-h)/b)).filter (fun t=>(t/K)%b=v)

private def sliceImage159 (b h K v:ℕ):Finset ℕ:=
  (digitSlice159 b h K v).image (fun t=>rumorSeq b (b^(h+1)*K-h) (b*t) h)

private def sliceMissing159 (b h K v:ℕ):Finset ℕ:=
  (terminalGrid b h K).filter (fun y=>y∉sliceImage159 b h K v)

private theorem word_nonempty159 (b h r:ℕ) (hr:r∈wordResidues b h):
    0 < (wordFiber157 b h r).card := by
  obtain ⟨a,ha,hA⟩:=Finset.mem_image.mp hr
  exact Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,hA⟩⟩

private theorem grid_capacity_formula159 (b h K j r:ℕ) (hb:0 < b) (hr:r < b^h):
    fullCapacity159 b h (b*(b^h*j+r))=b*(wordFiber157 b h r).card := by
  dsimp[fullCapacity159]
  rw[Nat.mul_div_cancel_left _ hb,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hr]

theorem saturated_slice159 (b h K v y:ℕ) (hb:1 < b) (hh:0 < h) (hK:h≤K)
    (hv:v < b) (hy:y∈terminalGrid b h K) (hd:gridDeficit159 b h K y=0):
    y∈sliceImage159 b h K v := by
  classical
  obtain ⟨⟨j,r⟩,hj,rfl⟩:=Finset.mem_image.mp hy
  have hj':j < K:=Finset.mem_range.mp (Finset.mem_product.mp hj).1
  have hrMem:r∈wordResidues b h:=(Finset.mem_product.mp hj).2
  have hr:=residue_bound157 b h r (by omega:0 < b) hrMem
  have hC:=word_nonempty159 b h r hrMem
  have hFull:(actualFiber157 b h K (b*(b^h*j+r))).card=b*(wordFiber157 b h r).card:=by
    have E:=actual_multiplicity_upper159 b h K j r hb hh hK hj' hr
    change gridDeficit159 b h K (b*(b^h*j+r))=0 at hd
    unfold gridDeficit159 at hd
    rw[grid_capacity_formula159 b h K j r (by omega) hr] at hd
    omega
  by_contra hn
  let S:=actualFiber157 b h K (b*(b^h*j+r))
  let T:=((Finset.range b).erase v).product (wordFiber157 b h r)
  have hMap (t:ℕ)(ht:t∈S):fiberCoord159 b h K t∈T:=by
    have E:=fiber_coord_mem159 b h K j r t hb hh hK hj' hr ht
    obtain ⟨h0,h1⟩:=Finset.mem_product.mp E
    have hne:(fiberCoord159 b h K t).1≠v:=by
      intro hEq
      apply hn
      have H1: t∈digitSlice159 b h K v:=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,hEq⟩
      exact Finset.mem_image.mpr ⟨t,H1,(Finset.mem_filter.mp ht).2⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hne,h0⟩,h1⟩
  have L:=Finset.card_le_card_of_injOn (fiberCoord159 b h K) hMap
    (fiber_coord_inj159 b h K j r hb hh hK)
  change S.card≤(((Finset.range b).erase v) ×ˢ wordFiber157 b h r).card at L
  rw[Finset.card_product,Finset.card_erase_of_mem (Finset.mem_range.mpr hv),Finset.card_range] at L
  change (actualFiber157 b h K (b*(b^h*j+r))).card≤_ at L
  rw[hFull] at L
  have E:b-1+1=b:=Nat.sub_add_cancel (by omega)
  nlinarith only[L,hC,congrArg (fun z:ℕ=>z*(wordFiber157 b h r).card) E]

theorem slice_terminate159 (b h K v:ℕ) (hb:1 < b) (hh:0 < h) (hK:h≤K)
    (hv:v < b) (hSlice:∀ t∈digitSlice159 b h K v,∃ k,rumorSeq b (b^(h+1)*K-h) (b*t) k=0)
    (hMissing:∀ y∈sliceMissing159 b h K v,0 < y→∃ k,rumorSeq b (b^(h+1)*K) y k=0):
    ∀ y∈positiveGrid157 b h K,∃ k,rumorSeq b (b^(h+1)*K) y k=0 := by
  intro y hy
  obtain ⟨hY,hyG⟩:=Finset.mem_erase.mp hy
  by_cases hI:y∈sliceImage159 b h K v
  · obtain ⟨t,ht,hT⟩:=Finset.mem_image.mp hI
    obtain ⟨k,hk⟩:=hSlice t ht
    have hM:(b^(h+1)*K-h)+h=b^(h+1)*K:=by
      apply Nat.sub_add_cancel
      have E:=Nat.mul_le_mul_right K (show 1≤b^(h+1) from Nat.one_le_of_lt (pow_pos (show 0<b by omega) _))
      omega
    have J:h≤k:=by
      by_contra hn
      have E:=shifted155 b (b^(h+1)*K-h) (b*t) k (h-k)
      rw[show k+(h-k)=h by omega,hk,PrimeBlock153.zero_state,hT] at E
      exact hY E.symm
    have E:=shifted155 b (b^(h+1)*K-h) (b*t) h (k-h)
    rw[hM,hT,show h+(k-h)=k by omega,hk] at E
    exact ⟨k-h,E⟩
  · exact hMissing y (Finset.mem_filter.mpr ⟨hyG,hI⟩) (by omega)

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

private theorem low_code159 (b k a:ℕ) (hb:1 < b) (ha:a < b^(k+1)):
    wordCode b (k+1) a=a%b+b*(wordCode b k (a/b)+a/b) := by
  induction k generalizing a with
  |zero=>
    have h:a < b:=by simpa using ha
    simp[wordCode,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h]
  |succ k ih=>
    let P:=b^(k+1)
    let q:=a/P
    let c:=a%P
    have hP:0 < P:=pow_pos (by omega) _
    have hc:c < P:=Nat.mod_lt _ hP
    have hA:a=q*P+c:=by
      have E:=Nat.mod_add_div a P
      dsimp[q,c];nlinarith only[E]
    have hD:b∣P:=by dsimp[P];rw[pow_succ'];exact dvd_mul_right b (b^k)
    have hRem:a%b=c%b:=by
      rw[hA,show q*P=b*(q*b^k) by dsimp[P];rw[pow_succ'];ring,Nat.mul_add_mod_self_left]
    have hDiv:a/b=q*b^k+c/b:=by
      rw[hA,show q*P=b*(q*b^k) by dsimp[P];rw[pow_succ'];ring,Nat.mul_add_div (by omega:0 < b)]
    have hCdiv:c/b < b^k:=by
      apply (Nat.div_lt_iff_lt_mul (by omega:0 < b)).mpr
      dsimp[P] at hc;rw[←pow_succ];exact hc
    have hCode:=res_add_digit b (k+1) q c (by omega) hc
    have hCode':=res_add_digit b k q (c/b) (by omega) hCdiv
    rw[←hA] at hCode
    rw[hCode,hRem,hDiv,hCode',ih c hc]
    rw[pow_succ b k]
    ring

private theorem word_code_bound159 (b k a:ℕ) (hb:0 < b):wordCode b k a≤k*a := by
  induction k generalizing a with
  |zero=>simp[wordCode]
  |succ k ih=>
    let P:=b^k
    have E:=Nat.mod_add_div a P
    have I:=ih (a%P)
    have J:=Nat.mul_le_mul_right (a%P) (show k≤k+1 by omega)
    rw[wordCode]
    change wordCode b k (a%P)+(a/P)*(k+1)*P≤(k+1)*a
    have F:=congrArg (fun z:ℕ=>z*(k+1)) E
    nlinarith only[I,J,F]

theorem inverse_margin159 (b M x k a z:ℕ) (hb:1 < b) (ha:a < b^k)
    (hz:z+(b^(k+1)-1)≤M+k)
    (hE:z+(M+k+1)*a=b^k*x+wordCode b k a):
    rumorSeq b M x k=z ∧ x < M := by
  induction k generalizing a z with
  |zero=>
    have hA:a=0:=by simpa using ha
    subst a
    simp only[rumorSeq,wordCode,pow_zero,one_mul,mul_zero,add_zero] at hE ⊢
    simp only[zero_add,pow_one] at hz
    exact ⟨hE.symm,by omega⟩
  |succ k ih=>
    let L:=M+k+1
    let d:=a%b
    let c:=a/b
    let u:=(z+L*d)/b
    have hd:d < b:=Nat.mod_lt _ (by omega)
    have hc:c < b^k:=by
      apply (Nat.div_lt_iff_lt_mul (by omega:0 < b)).mpr
      rw[←pow_succ];exact ha
    have hA:d+b*c=a:=Nat.mod_add_div _ _
    have hCode:=low_code159 b k a hb ha
    change wordCode b (k+1) a=d+b*(wordCode b k c+c) at hCode
    have hEq:z+L*d+b*L*c=b*(b^k*x+wordCode b k c):=by
      rw[hCode,pow_succ] at hE
      have E:=congrArg (fun v:ℕ=>(L+1)*v) hA
      change z+(L+1)*a=b^k*b*x+(d+b*(wordCode b k c+c)) at hE
      nlinarith only[hE,E]
    have hMod:(z+L*d)%b=0:=by
      have E:=congrArg (fun v:ℕ=>v%b) hEq
      rw[show b*L*c=b*(L*c) by ring,Nat.add_mul_mod_self_left,Nat.mul_mod_right] at E
      exact E
    have hU:b*u=z+L*d:=by
      have E:=Nat.mod_add_div (z+L*d) b
      rw[hMod,zero_add] at E
      exact E
    have hLift:u+(M+k+1)*c=b^k*x+wordCode b k c:=by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < b by omega)
      change b*(u+L*c)=b*(b^k*x+wordCode b k c)
      rw[mul_add,hU]
      nlinarith only[hEq]
    have hB:0 < b^(k+1):=pow_pos (by omega) _
    have hZ:z+b^(k+1)*b≤L+1:=by
      have J:0 < b^(k+1+1):=pow_pos (by omega) _
      have E:b^(k+1+1)-1+1=b^(k+1+1):=Nat.sub_add_cancel (by omega)
      change z+(b^(k+1+1)-1)≤L at hz
      rw[pow_succ b (k+1)] at E hz
      omega
    have hD: L*d+L≤L*b:=by
      have E:=Nat.mul_le_mul_left L (show d+1≤b by omega)
      nlinarith only[E]
    have hU2:u+b^(k+1)≤L:=by
      by_contra hn
      have E:=Nat.mul_le_mul_left b (show L+1≤u+b^(k+1) by omega)
      nlinarith only[E,hU,hZ,hD,hb]
    have hMargin:u+(b^(k+1)-1)≤M+k:=by dsimp[L] at hU2;omega
    obtain ⟨hTraj,hX⟩:=ih c u hc hMargin hLift
    have hzL:z < L:=by
      have J:2≤b^(k+1+1):=by
        have E:=Nat.pow_le_pow_right (by omega:0 < b) (show 1≤k+1+1 by omega)
        exact (show 2≤b by omega).trans (by simpa only[pow_one] using E)
      change z+(b^(k+1+1)-1)≤L at hz
      omega
    refine ⟨?_,hX⟩
    rw[rumorSeq,hTraj]
    rw[show k+1+M=L by dsimp[L];omega]
    rw[hU,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hzL]

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

theorem interior_preimage159 (b h K a j r w:ℕ)
    (hb:1 < b) (hh:0 < h) (hK:h≤K) (hd:b∣h)
    (ha:a < b^(h-1)) (hj:j+1 < K) (hr:wordCode b (h-1) a%b^h=r) (hw:w < b):
    let H:=b^(h+1)*K
    let P:=b^h
    let z:=P*(w*K+j)+r
    ∃ t∈actualFiber157 b h K (b*(P*j+r)),
      rumorSeq b (H-h) (b*t) (h-1)=z ∧
      z+H*a=P*t+wordCode b (h-1) a := by
  let H:=b^(h+1)*K
  let P:=b^h
  let D:=wordCode b (h-1) a
  let c:=D/P
  let z:=P*(w*K+j)+r
  let t:=a*b*K+w*K+j-c
  have hP:0 < P:=pow_pos (by omega) _
  have hK0:0 < K:=by omega
  have hH:b*P*K=H:=by dsimp[H,P];rw[pow_succ']
  have hD:D≤(h-1)*a:=word_code_bound159 b (h-1) a (by omega)
  have hC:c≤a*b*K:=by
    have E:=Nat.div_le_self D P
    have J:=Nat.mul_le_mul_right a (show h-1≤K by omega)
    have I:K≤b*K:=by simpa only[one_mul] using Nat.mul_le_mul_right K (show 1≤b by omega)
    have V:=Nat.mul_le_mul_right a I
    dsimp[c];nlinarith only[E,hD,J,V]
  have hT:t+c=a*b*K+w*K+j:=Nat.sub_add_cancel (by omega)
  have hCD:r+P*c=D:=by
    have E:=Nat.mod_add_div D P
    change D%P=r at hr
    rw[hr] at E;exact E
  have hR:r < P:=by rw[←hr];exact Nat.mod_lt _ hP
  have hEq:z+H*a=P*t+D:=by
    dsimp[z]
    have E:=congrArg (fun z:ℕ=>P*z) hT
    nlinarith only[E,hCD,hH]
  have hBig:h < H:=by
    have I:=Nat.pow_le_pow_right (by omega:0 < b) (show 1≤h+1 by omega)
    have J:2≤b^(h+1):=(show 2≤b by omega).trans (by simpa only[pow_one] using I)
    have E:=Nat.mul_le_mul_right K J
    dsimp[H];omega
  have hM:H-h+(h-1)=H-1:=by omega
  have hMargin:z+(P-1)≤H-1:=by
    have J:=Nat.mul_le_mul_right K (show w+1≤b by omega)
    have L:w*K+j+2≤b*K:=by nlinarith only[J,hj]
    have E:=Nat.mul_le_mul_left P L
    have F:P*(b*K)=H:=by nlinarith only[hH]
    dsimp[z]
    have G:P-1+1=P:=Nat.sub_add_cancel (by omega)
    have Q:H-1+1=H:=Nat.sub_add_cancel (by omega)
    nlinarith only[E,F,G,Q,hR]
  have hEq':z+(H-h+(h-1)+1)*a=b^(h-1)*(b*t)+wordCode b (h-1) a:=by
    rw[hM,show H-1+1=H by omega,show b^(h-1)*(b*t)=P*t by
      dsimp[P];rw[show b^h=b^(h-1)*b by rw[←pow_succ,show h-1+1=h by omega]];ring]
    exact hEq
  have hMargin':z+(b^((h-1)+1)-1)≤H-h+(h-1):=by
    rw[show h-1+1=h by omega,hM];exact hMargin
  obtain ⟨hTraj,hX⟩:=inverse_margin159 b (H-h) (b*t) (h-1) a z hb ha hMargin' hEq'
  have hDiv:b∣H-h:=by
    apply Nat.dvd_sub _ hd
    exact ⟨P*K,by rw[←hH];ring⟩
  have ht:t < (H-h)/b:=by
    have E:b*((H-h)/b)=H-h:=Nat.mul_div_cancel' hDiv
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    rw[E];exact hX
  have hLast:rumorSeq b (H-h) (b*t) h=b*z%H:=by
    have E:rumorSeq b (H-h) (b*t) (h-1+1)=b*z%H:=by
      rw[rumorSeq,hTraj];congr 1;omega
    simpa only[show h-1+1=h by omega] using E
  have hTarget:b*z%H=b*(P*j+r):=by
    dsimp[z]
    rw[←hH,show b*P*K=b*(P*K) by ring,Nat.mul_mod_mul_left]
    congr 1
    rw[show P*(w*K+j)+r=(P*j+r)+(P*K)*w by ring,Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    have J:=Nat.mul_le_mul_right P (show j+1≤K by omega)
    nlinarith only[J,hR]
  refine ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,hLast.trans hTarget⟩,hTraj,hEq⟩

theorem interior_saturated159 (b h K j r:ℕ) (hb:1 < b) (hh:0 < h) (hK:h≤K)
    (hd:b∣h) (hj:j+1 < K) (hr:r < b^h):
    (actualFiber157 b h K (b*(b^h*j+r))).card=b*(wordFiber157 b h r).card := by
  classical
  let H:=b^(h+1)*K
  let P:=b^h
  let S:Finset (ℕ×ℕ):=(Finset.range b).product (wordFiber157 b h r)
  have hP:0 < P:=pow_pos (by omega) _
  have hD (a:ℕ)(ha:a < b^(h-1)):wordCode b (h-1) a < H:=by
    have E:=word_code_bound159 b (h-1) a (by omega)
    have J:=Nat.mul_le_mul_right a (show h-1≤K by omega)
    have Ka:=Nat.mul_lt_mul_of_pos_left ha (by omega:0 < K)
    have Pow:b^(h-1)≤b^(h+1):=Nat.pow_le_pow_right (by omega) (by omega)
    have L:=Nat.mul_le_mul_left K Pow
    dsimp[H];nlinarith only[E,J,Ka,L]
  have hPre (z:ℕ×ℕ)(hz:z∈S):
      ∃ t∈actualFiber157 b h K (b*(P*j+r)),
        rumorSeq b (H-h) (b*t) (h-1)=P*(z.1*K+j)+r ∧
        P*(z.1*K+j)+r+H*z.2=P*t+wordCode b (h-1) z.2 := by
    obtain ⟨hw,ha⟩:=Finset.mem_product.mp hz
    exact interior_preimage159 b h K z.2 j r z.1 hb hh hK hd
      (Finset.mem_range.mp (Finset.mem_filter.mp ha).1) hj (Finset.mem_filter.mp ha).2 (Finset.mem_range.mp hw)
  choose! f hf hZ hE using hPre
  have hInj:Set.InjOn f (↑S):=by
    intro z hz u hu hEq
    have Z:=hZ z hz
    have U:=hZ u hu
    rw[hEq] at Z
    have hW:z.1=u.1:=by
      have E:P*(z.1*K+j)=P*(u.1*K+j):=by omega
      have L:=Nat.eq_of_mul_eq_mul_left hP E
      exact Nat.eq_of_mul_eq_mul_right (by omega:0 < K) (by omega)
    have E:=hE z hz;have F:=hE u hu
    rw[hEq,hW] at E
    have hDz:=hD z.2 (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hz).2).1)
    have hDu:=hD u.2 (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hu).2).1)
    have hA:z.2=u.2:=by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hlt|hlt
      · have J:=Nat.mul_le_mul_left H (show z.2+1≤u.2 by omega)
        nlinarith only[E,F,J,hDu,Nat.zero_le (wordCode b (h-1) z.2)]
      · have J:=Nat.mul_le_mul_left H (show u.2+1≤z.2 by omega)
        nlinarith only[E,F,J,hDz,Nat.zero_le (wordCode b (h-1) u.2)]
    exact Prod.ext hW hA
  have C:=Finset.card_le_card_of_injOn f hf hInj
  change ((Finset.range b) ×ˢ wordFiber157 b h r).card≤(actualFiber157 b h K (b*(P*j+r))).card at C
  rw[Finset.card_product,Finset.card_range] at C
  exact Nat.le_antisymm (actual_multiplicity_upper159 b h K j r hb hh hK (by omega) hr) C

theorem deficit_top_band159 (b h K y:ℕ) (hb:1 < b) (hh:0 < h) (hK:h≤K)
    (hd:b∣h) (hy:y∈terminalGrid b h K) (hDef:0 < gridDeficit159 b h K y):
    ∃ r∈wordResidues b h,y=b*(b^h*(K-1)+r) := by
  obtain ⟨⟨j,r⟩,hj,rfl⟩:=Finset.mem_image.mp hy
  have hj':j < K:=Finset.mem_range.mp (Finset.mem_product.mp hj).1
  have hrMem:r∈wordResidues b h:=(Finset.mem_product.mp hj).2
  have hr:=residue_bound157 b h r (by omega:0 < b) hrMem
  have hLast:j=K-1:=by
    by_contra hn
    have E:=interior_saturated159 b h K j r hb hh hK hd (by omega) hr
    change 0 < gridDeficit159 b h K (b*(b^h*j+r)) at hDef
    unfold gridDeficit159 at hDef
    rw[grid_capacity_formula159 b h K j r (by omega) hr,E,Nat.sub_self] at hDef
    omega
  exact ⟨r,hrMem,by simp[hLast]⟩

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

private def topBand159 (b h K:ℕ):Finset ℕ:=
    (wordResidues b h).image (fun r=>b*(b^h*(K-1)+r))

private theorem top_band_subset159 (b h K:ℕ) (hK:0 < K):
    topBand159 b h K⊆terminalGrid b h K := by
  intro y hy
  obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hy
  exact Finset.mem_image.mpr ⟨(K-1,r),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),hr⟩,rfl⟩

private theorem aligned_ceil159 (b h:ℕ) (hb:0 < b) (hd:b∣h):
    (h+b-1)/b=h/b := by
  obtain ⟨q,rfl⟩:=hd
  rw[show b*q+b-1=b*q+(b-1) by omega,Nat.mul_add_div hb,Nat.div_eq_of_lt (by omega:b-1 < b),add_zero,Nat.mul_div_cancel_left _ hb]

theorem top_band_deficit159 (b h K:ℕ) (hb:1 < b) (hh:0 < h) (hK:h≤K) (hd:b∣h):
    ∑ y∈topBand159 b h K,gridDeficit159 b h K y=h/b := by
  have E:∑ y∈topBand159 b h K,gridDeficit159 b h K y=
      ∑ y∈terminalGrid b h K,gridDeficit159 b h K y:=by
    apply Finset.sum_subset (top_band_subset159 b h K (by omega))
    intro y hy hn
    by_contra hPos
    obtain ⟨r,hr,hEq⟩:=deficit_top_band159 b h K y hb hh hK hd hy (by omega)
    exact hn (Finset.mem_image.mpr ⟨r,hr,hEq.symm⟩)
  rw[E,total_deficit159 b h K hb hh hK,aligned_ceil159 b h (by omega) hd]

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

private def boundaryBad161 (b:ℕ):ℕ→ℕ→ℕ→Prop
  | 0, _, g => g=0
  | k+1,a,g => g=0 ∨ (a%b=b-1 ∧ ∃ g':ℕ,g=b*(g'+1) ∧ boundaryBad161 b k (a/b) g')

private theorem prefix_append161 (b M x k:ℕ):
    prefixWord159 b (k+1) M x=b*prefixWord159 b k M x+
      b*rumorSeq b M x k/(M+k+1) := by
  induction k generalizing M x with
  | zero=>simp[prefixWord159,rumorSeq]
  | succ k ih=>
    let y:=b*x%(M+1)
    let q:=b*x/(M+1)
    have I:=ih (M+1) y
    have E:=shifted_one157 b M x k
    change rumorSeq b (M+1) y k=rumorSeq b M x (1+k) at E
    rw[show 1+k=k+1 by omega] at E
    change q*b^(k+1)+prefixWord159 b (k+1) (M+1) y=
      b*(q*b^k+prefixWord159 b k (M+1) y)+b*rumorSeq b M x (k+1)/(M+(k+1)+1)
    rw[I,E,show M+1+k+1=M+(k+1)+1 by omega,pow_succ]
    ring

private theorem prefix_word_unique161 (b M x k a z:ℕ) (hb:1  <  b)
    (hM:(k+1)*b^(k+1) ≤ M) (ha:a  <  b^k) (hx:x  <  M)
    (hZ:rumorSeq b M x k=z) (hE:z+(M+k+1)*a=b^k*x+wordCode b k a):
    prefixWord159 b k M x=a := by
  let c:=prefixWord159 b k M x
  obtain ⟨hc,_,hF⟩:=prefix_exact159 b M x k hb hx
  change c  <  b^k at hc
  change rumorSeq b M x k+(M+k+1)*c=b^k*x+wordCode b k c at hF
  rw[hZ] at hF
  have hD (t:ℕ)(ht:t  <  b^k):wordCode b k t  <  M+k+1:=by
    have E:=word_code_bound159 b k t (by omega)
    have I:=Nat.mul_le_mul_left k ht.le
    have J:=Nat.pow_le_pow_right (by omega:0  <  b) (show k ≤ k+1 by omega)
    have K:=Nat.mul_le_mul (show k ≤ k+1 by omega) J
    omega
  have haD:=hD a ha
  have hcD:=hD c hc
  change c=a
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · have J:=Nat.mul_le_mul_left (M+k+1) (show c+1 ≤ a by omega)
    nlinarith only[hE,hF,J,haD,Nat.zero_le (wordCode b k c)]
  · have J:=Nat.mul_le_mul_left (M+k+1) (show a+1 ≤ c by omega)
    nlinarith only[hE,hF,J,hcD,Nat.zero_le (wordCode b k a)]

private theorem affine_reverse161 (b M x k a z:ℕ) (hb:1  <  b) (ha:a  <  b^(k+1))
    (hz:z  <  M+k+1) (hE:z+(M+k+2)*a=b^(k+1)*x+wordCode b (k+1) a):
    let L:=M+k+1
    let d:=a%b
    let c:=a/b
    let u:=(z+L*d)/b
    c  <  b^k ∧ u ≤ M+k ∧ b*u=z+L*d ∧
      u+(M+k+1)*c=b^k*x+wordCode b k c := by
  let L:=M+k+1
  let d:=a%b
  let c:=a/b
  let u:=(z+L*d)/b
  have hd:d  <  b:=Nat.mod_lt _ (by omega)
  have hc:c  <  b^k:=by
    apply (Nat.div_lt_iff_lt_mul (by omega:0  <  b)).mpr
    rw[←pow_succ];exact ha
  have hA:d+b*c=a:=Nat.mod_add_div _ _
  have hCode:=low_code159 b k a hb ha
  change wordCode b (k+1) a=d+b*(wordCode b k c+c) at hCode
  have hEq:z+L*d+b*L*c=b*(b^k*x+wordCode b k c):=by
    rw[hCode,pow_succ] at hE
    have E:=congrArg (fun v:ℕ=>(L+1)*v) hA
    change z+(L+1)*a=b^k*b*x+(d+b*(wordCode b k c+c)) at hE
    nlinarith only[hE,E]
  have hMod:(z+L*d)%b=0:=by
    have E:=congrArg (fun v:ℕ=>v%b) hEq
    rw[show b*L*c=b*(L*c) by ring,Nat.add_mul_mod_self_left,Nat.mul_mod_right] at E
    exact E
  have hU:b*u=z+L*d:=by
    have E:=Nat.mod_add_div (z+L*d) b
    rw[hMod,zero_add] at E
    exact E
  have hLift:u+(M+k+1)*c=b^k*x+wordCode b k c:=by
    apply Nat.eq_of_mul_eq_mul_left (show 0  <  b by omega)
    change b*(u+L*c)=b*(b^k*x+wordCode b k c)
    rw[mul_add,hU]
    nlinarith only[hEq]
  have hU':u  <  L:=by
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    rw[hU]
    have I:=Nat.mul_le_mul_left L (show d+1 ≤ b by omega)
    change z < L at hz
    nlinarith only[I,hz]
  exact ⟨hc,by change u ≤ M+k;dsimp[L] at hU';omega,hU,hLift⟩

private theorem actual_reverse161 (b M x k a z:ℕ) (hb:1  <  b)
    (hM:(k+2)*b^(k+2) ≤ M) (ha:a  <  b^(k+1)) (hx:x  <  M)
    (hZ:rumorSeq b M x (k+1)=z) (hE:z+(M+k+2)*a=b^(k+1)*x+wordCode b (k+1) a):
    rumorSeq b M x k=(z+(M+k+1)*(a%b))/b := by
  let y:=rumorSeq b M x k
  let L:=M+k+1
  let q:=b*y/L
  have hA:=prefix_word_unique161 b M x (k+1) a z hb hM ha hx hZ hE
  have hAppend:=prefix_append161 b M x k
  change prefixWord159 b (k+1) M x=b*prefixWord159 b k M x+q at hAppend
  rw[hA] at hAppend
  have hy:y  <  M+k:=(prefix_exact159 b M x k hb hx).2.1
  have hq:q  <  b:=by
    apply (Nat.div_lt_iff_lt_mul (by dsimp[L];omega:0  <  L)).mpr
    apply Nat.mul_lt_mul_of_pos_left _ (by omega:0  <  b)
    dsimp[L];omega
  have hD:=congrArg (fun t:ℕ=>t%b) hAppend
  rw[Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hq] at hD
  have hZ':b*y%L=z:=by
    rw[rumorSeq,show k+1+M=L by dsimp[L];omega] at hZ
    exact hZ
  have E:=Nat.mod_add_div (b*y) L
  change b*y%L+L*q=b*y at E
  rw[hZ',←hD] at E
  change z+L*(a%b)=b*y at E
  change y=(z+L*(a%b))/b
  rw[E,Nat.mul_div_cancel_left _ (by omega:0  <  b)]

theorem inverse_exact161 (b M x k a z:ℕ) (hb:1  <  b)
    (hM:(k+1)*b^(k+1) ≤ M) (ha:a  <  b^k) (hz:z ≤ M+k)
    (hE:z+(M+k+1)*a=b^k*x+wordCode b k a):
    (rumorSeq b M x k=z ∧ x  <  M)↔¬boundaryBad161 b k a (M+k-z) := by
  induction k generalizing a z with
  | zero=>
    have h:a=0:=by simpa using ha
    subst a
    simp only[rumorSeq,wordCode,pow_zero,one_mul,mul_zero,add_zero] at hE
    simp only[rumorSeq,boundaryBad161,Nat.add_zero]
    omega
  | succ k ih=>
    let L:=M+k+1
    let d:=a%b
    let c:=a/b
    let u:=(z+L*d)/b
    change z ≤ L at hz
    by_cases hZ:z=L
    · have hBad:boundaryBad161 b (k+1) a (M+(k+1)-z):=by
        rw[boundaryBad161];left;dsimp[L] at hZ;omega
      constructor
      · intro H
        have J:rumorSeq b M x (k+1)  <  M+(k+1):=(prefix_exact159 b M x (k+1) hb H.2).2.1
        rw[H.1] at J;dsimp[L] at hZ;omega
      · intro H;exact (H hBad).elim
    have hzL:z  <  L:=by omega
    obtain ⟨hc,hu,hStep,hPrev⟩:=affine_reverse161 b M x k a z hb ha hzL hE
    change c  <  b^k at hc
    change u ≤ M+k at hu
    change b*u=z+L*d at hStep
    change u+(M+k+1)*c=b^k*x+wordCode b k c at hPrev
    have hM':(k+1)*b^(k+1) ≤ M:=by
      have E:=Nat.pow_le_pow_right (by omega:0  <  b) (show k+1 ≤ k+2 by omega)
      have I:=Nat.mul_le_mul (show k+1 ≤ k+2 by omega) E
      exact I.trans hM
    have hForward:(rumorSeq b M x (k+1)=z ∧ x  <  M)↔(rumorSeq b M x k=u ∧ x  <  M):=by
      constructor
      · intro H;exact ⟨actual_reverse161 b M x k a z hb hM ha H.2 H.1 hE,H.2⟩
      · intro H
        refine ⟨?_,H.2⟩
        rw[rumorSeq,H.1,show k+1+M=L by dsimp[L];omega,hStep,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hzL]
    rw[hForward,ih c u hM' hc hu hPrev]
    change (¬boundaryBad161 b k c (M+k-u))↔¬boundaryBad161 b (k+1) a (M+(k+1)-z)
    have hg:0  <  L-z:=by omega
    by_cases hd:d=b-1
    · have hG:L-z=b*((M+k-u)+1):=by
        have I:=congrArg (fun t:ℕ=>L*t) (Nat.sub_add_cancel (show 1 ≤ b by omega))
        rw[hd] at hStep
        have J:=congrArg (fun t:ℕ=>b*t) (Nat.sub_add_cancel hu)
        have K:L-z+z=L:=Nat.sub_add_cancel hzL.le
        dsimp[L] at *
        nlinarith only[I,J,K,hStep]
      have hBad:boundaryBad161 b (k+1) a (M+(k+1)-z)↔boundaryBad161 b k c (M+k-u):=by
        rw[boundaryBad161]
        change (L-z=0 ∨ (d=b-1 ∧ ∃ g':ℕ,L-z=b*(g'+1) ∧ boundaryBad161 b k c g'))↔_
        rw[hG,hd]
        simp only[true_and]
        constructor
        · rintro (H|⟨g',H,hB⟩)
          · omega
          · have J:=Nat.eq_of_mul_eq_mul_left (show 0 < b by omega) H
            have Eq:g'=M+k-u:=by omega
            simpa only[Eq] using hB
        · intro H;exact Or.inr ⟨M+k-u,rfl,H⟩
      exact not_congr hBad.symm
    · have hD:d+2 ≤ b:=by
        have I:d  <  b:=Nat.mod_lt _ (by omega)
        omega
      have hUmargin:u+(b^(k+1)-1) ≤ M+k:=by
        have J:=Nat.mul_le_mul_left L hD
        have I:b*u+L  <  b*L:=by nlinarith only[J,hStep,hzL]
        have Pow:b*b^(k+1) ≤ L:=by
          have J':b^(k+2) ≤ (k+2)*b^(k+2):=by simpa only[one_mul] using Nat.mul_le_mul_right (b^(k+2)) (show 1 ≤ k+2 by omega)
          rw[←pow_succ']
          have HM2:(k+2)*b^(k+2) ≤ M:=hM
          exact J'.trans (HM2.trans (by dsimp[L];omega))
        have K:b*(u+b^(k+1))  <  b*L:=by nlinarith only[I,Pow]
        have K':u+b^(k+1)  <  L:=Nat.lt_of_mul_lt_mul_left K
        dsimp[L] at K';omega
      have hPrevGood:=inverse_margin159 b M x k c u hb hc hUmargin hPrev
      have hPrevNot:(¬boundaryBad161 b k c (M+k-u)):=(ih c u hM' hc hu hPrev).mp hPrevGood
      have hNowNot:¬boundaryBad161 b (k+1) a (M+(k+1)-z):=by
        rw[boundaryBad161]
        change ¬(L-z=0 ∨ (d=b-1 ∧ _))
        simp[hg.ne',hd]
      exact ⟨fun _=>hNowNot,fun _=>hPrevNot⟩

end PrimeImage155

namespace PrimeImage155

private def maximalGap161 (b:ℕ):ℕ→ℕ
  | 0 => 0
  | l+1 => b*(maximalGap161 b l+1)

private theorem low_remainder161 (b a l:ℕ) (hb:0  <  b):
    a%b^(l+1)=b*((a/b)%b^l)+a%b := by
  let P:=b^l
  let c:=a/b
  let d:=a%b
  let r:=c%P
  have hP:0  <  P:=pow_pos hb _
  have hd:d  <  b:=Nat.mod_lt _ hb
  have hr:r  <  P:=Nat.mod_lt _ hP
  have hA:d+b*c=a:=Nat.mod_add_div _ _
  have hC:r+P*(c/P)=c:=Nat.mod_add_div _ _
  have E:a=(b*P)*(c/P)+(b*r+d):=by
    have H:=congrArg (fun z:ℕ=>b*z) hC
    nlinarith only[hA,H]
  have hB:b*r+d  <  b*P:=by
    have J:=Nat.mul_le_mul_left b (show r+1 ≤ P by omega)
    nlinarith only[J,hd]
  rw[show b^(l+1)=b*P by dsimp[P];rw[pow_succ']]
  change a%(b*P)=b*r+d
  rw[E,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hB]

private theorem max_remainder161 (b a l:ℕ) (hb:1  <  b):
    a%b^(l+1)=b^(l+1)-1 ↔ a%b=b-1 ∧ (a/b)%b^l=b^l-1 := by
  let P:=b^l
  let d:=a%b
  let r:=(a/b)%P
  have hP:0  <  P:=pow_pos (by omega) _
  have hd:d  <  b:=Nat.mod_lt _ (by omega)
  have E:b*P-1=b*(P-1)+(b-1):=by
    have I:=congrArg (fun z:ℕ=>b*z) (Nat.sub_add_cancel (show 1 ≤ P by omega))
    have J:b*P-1+1=b*P:=Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.mul_pos (by omega:0 < b) hP))
    have K:b-1+1=b:=Nat.sub_add_cancel (by omega)
    nlinarith only[I,J,K]
  rw[low_remainder161 b a l (by omega),show b^(l+1)=b*P by dsimp[P];rw[pow_succ'],E]
  change b*r+d=b*(P-1)+(b-1)↔d=b-1∧r=P-1
  constructor
  · intro H
    have J:=congrArg (fun z:ℕ=>z%b) H
    rw[Nat.mul_add_mod_self_left,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt (by omega:b-1  <  b)] at J
    refine ⟨J,?_⟩
    rw[J] at H
    exact Nat.eq_of_mul_eq_mul_left (by omega:0  <  b) (by omega)
  · rintro ⟨h1,h2⟩;rw[h1,h2]

theorem boundary_criterion161 (b k a g:ℕ) (hb:1  <  b):
    boundaryBad161 b k a g↔∃ l ≤ k,a%b^l=b^l-1 ∧ g=maximalGap161 b l := by
  induction k generalizing a g with
  | zero=>
    rw[boundaryBad161]
    constructor
    · intro H;exact ⟨0,by omega,by simp[Nat.mod_one],by simpa[maximalGap161] using H⟩
    · rintro ⟨l,hl,_,hG⟩
      have h:l=0:=by omega
      simpa only[h,maximalGap161] using hG
  | succ k ih=>
    rw[boundaryBad161]
    constructor
    · rintro (H|⟨hd,g',hG,hBad⟩)
      · exact ⟨0,by omega,by simp[Nat.mod_one],by simpa[maximalGap161] using H⟩
      · obtain ⟨l,hl,hR,hGap⟩:=(ih (a/b) g').mp hBad
        refine ⟨l+1,by omega,(max_remainder161 b a l hb).mpr ⟨hd,hR⟩,?_⟩
        rw[maximalGap161,←hGap,hG]
    · rintro ⟨l,hl,hR,hGap⟩
      cases l with
      | zero => left;simpa[maximalGap161] using hGap
      | succ l => 
        obtain ⟨hd,hRem⟩:=(max_remainder161 b a l hb).mp hR
        right
        refine ⟨hd,maximalGap161 b l,?_,(ih (a/b) (maximalGap161 b l)).mpr ⟨l,by omega,hRem,rfl⟩⟩
        simpa only[maximalGap161] using hGap

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

private def slotStart161 (b h K j w a:ℕ):ℕ:=
    a*b*K+w*K+j-wordCode b (h-1) a/b^h
private def slotPrefix161 (b h K j r w:ℕ):ℕ:=b^h*(w*K+j)+r
private def slotBad161 (b h K j r w a:ℕ):Prop:=
    j+1=K ∧ w+1=b ∧ boundaryBad161 b (h-1) a (b^h-1-r)
private noncomputable def goodSlots161 (b h K j r:ℕ):Finset (ℕ×ℕ):=by
  classical
  exact ((Finset.range b).product (wordFiber157 b h r)).filter
    (fun z=>¬slotBad161 b h K j r z.1 z.2)
private noncomputable def badWordFiber161 (b h r:ℕ):Finset ℕ:=by
  classical
  exact (wordFiber157 b h r).filter (fun a=>boundaryBad161 b (h-1) a (b^h-1-r))

private theorem aligned_size161 (b h K:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K):
    let H:=b^(h+1)*K
    h*b^h ≤ H-h ∧ h  <  H := by
  let P:=b^h
  let H:=b^(h+1)*K
  have hP:0  <  P:=pow_pos (by omega) _
  have hPow:H=b*P*K:=by dsimp[H,P];rw[pow_succ']
  have I:=Nat.mul_le_mul (show 2 ≤ b by omega) hK
  have J:=Nat.mul_le_mul_right P I
  have K':h ≤ h*P:=by simpa only[mul_one] using Nat.mul_le_mul_left h (show 1 ≤ P by omega)
  have E:2*h*P ≤ H:=by nlinarith only[J,hPow]
  have E':h*P+h≤H:=by nlinarith only[E,K']
  change h*P≤H-h ∧ h<H
  exact ⟨by omega,by omega⟩

private theorem slot_affine161 (b h K a j r w:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K)
    (ha:a  <  b^(h-1)) (hj:j < K) (hr:wordCode b (h-1) a%b^h=r) (hw:w < b):
    let H:=b^(h+1)*K
    let P:=b^h
    let z:=slotPrefix161 b h K j r w
    let t:=slotStart161 b h K j w a
    z ≤ H-1 ∧ z+H*a=P*t+wordCode b (h-1) a := by
  let H:=b^(h+1)*K
  let P:=b^h
  let D:=wordCode b (h-1) a
  let c:=D/P
  let z:=slotPrefix161 b h K j r w
  let t:=slotStart161 b h K j w a
  have hP:0  <  P:=pow_pos (by omega) _
  have hK0:0  <  K:=by omega
  have hH:b*P*K=H:=by dsimp[H,P];rw[pow_succ']
  have hD:D ≤ (h-1)*a:=word_code_bound159 b (h-1) a (by omega)
  have hC:c ≤ a*b*K:=by
    have E:=Nat.div_le_self D P
    have J:=Nat.mul_le_mul_right a (show h-1 ≤ K by omega)
    have I:K ≤ b*K:=by simpa only[one_mul] using Nat.mul_le_mul_right K (show 1 ≤ b by omega)
    have V:=Nat.mul_le_mul_right a I
    dsimp[c];nlinarith only[E,hD,J,V]
  have hT:t+c=a*b*K+w*K+j:=by
    change (a*b*K+w*K+j-c)+c=a*b*K+w*K+j
    exact Nat.sub_add_cancel (by omega)
  have hCD:r+P*c=D:=by
    have E:=Nat.mod_add_div D P
    change D%P=r at hr
    rw[hr] at E;exact E
  have hR:r  <  P:=by rw[←hr];exact Nat.mod_lt _ hP
  have hEq:z+H*a=P*t+D:=by
    change P*(w*K+j)+r+H*a=P*t+D
    have E:=congrArg (fun z:ℕ=>P*z) hT
    nlinarith only[E,hCD,hH]
  have hZ:z < H:=by
    have J:=Nat.mul_le_mul_right K (show w+1 ≤ b by omega)
    have L:w*K+j+1 ≤ b*K:=by nlinarith only[J,hj]
    have E:=Nat.mul_le_mul_left P L
    change P*(w*K+j)+r  <  H
    nlinarith only[E,hH,hR]
  exact ⟨by omega,hEq⟩

private theorem slot_margin161 (b h K j r w:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K)
    (hj:j < K) (hr:r  <  b^h) (hw:w < b) (hNot:¬(j+1=K ∧ w+1=b)):
    slotPrefix161 b h K j r w+(b^h-1) ≤ b^(h+1)*K-1 := by
  let H:=b^(h+1)*K
  let P:=b^h
  have hP:0  <  P:=pow_pos (by omega) _
  have hH:0  <  H:=by have J:=aligned_size161 b h K hb hh hK;omega
  have hW:w*K+j+2 ≤ b*K:=by
    by_cases hJ:j+1=K
    · have hW':w+2 ≤ b:=by omega
      have I:=Nat.mul_le_mul_right K hW'
      nlinarith only[I,hJ,hK,hh]
    · have I:=Nat.mul_le_mul_right K (show w+1 ≤ b by omega)
      nlinarith only[I,show j+2 ≤ K by omega]
  have E:=Nat.mul_le_mul_left P hW
  have F:P*(b*K)=H:=by dsimp[P,H];rw[pow_succ'];ring
  have G:P-1+1=P:=Nat.sub_add_cancel (by omega)
  have J:H-1+1=H:=Nat.sub_add_cancel (by omega)
  change r < P at hr
  change P*(w*K+j)+r+(P-1) ≤ H-1
  nlinarith only[E,F,G,J,hr]

private theorem slot_top_gap161 (b h K j r w:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K)
    (hj:j+1=K) (hw:w+1=b) (hr:r < b^h):
    b^(h+1)*K-1-slotPrefix161 b h K j r w=b^h-1-r := by
  let H:=b^(h+1)*K
  let P:=b^h
  let z:=slotPrefix161 b h K j r w
  have hP:0  <  P:=pow_pos (by omega) _
  have hH:P*(b*K)=H:=by dsimp[P,H];rw[pow_succ'];ring
  have hZ:z+P=H+r:=by
    change P*(w*K+j)+r+P=H+r
    have E:=congrArg (fun x:ℕ=>x*K) hw
    have F:=congrArg (fun x:ℕ=>P*x) (show w*K+j+1=b*K by nlinarith only[E,hj])
    nlinarith only[F,hH]
  change H-1-z=P-1-r
  omega

theorem slot_valid161 (b h K a j r w:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K) (hd:b∣h)
    (ha:a  <  b^(h-1)) (hj:j < K) (hr:wordCode b (h-1) a%b^h=r) (hw:w < b):
    let H:=b^(h+1)*K
    let P:=b^h
    let z:=slotPrefix161 b h K j r w
    let t:=slotStart161 b h K j w a
    (rumorSeq b (H-h) (b*t) (h-1)=z ∧ b*t  <  H-h)↔¬slotBad161 b h K j r w a := by
  let H:=b^(h+1)*K
  let P:=b^h
  let z:=slotPrefix161 b h K j r w
  let t:=slotStart161 b h K j w a
  obtain ⟨hZ,hE⟩:=slot_affine161 b h K a j r w hb hh hK ha hj hr hw
  change z ≤ H-1 at hZ
  change z+H*a=P*t+wordCode b (h-1) a at hE
  obtain ⟨hM,hBig⟩:=aligned_size161 b h K hb hh hK
  change h*P ≤ H-h at hM
  change h  <  H at hBig
  have hL:H-h+(h-1)=H-1:=by omega
  have hEq:z+(H-h+(h-1)+1)*a=b^(h-1)*(b*t)+wordCode b (h-1) a:=by
    rw[hL,show H-1+1=H by omega,show b^(h-1)*(b*t)=P*t by
      dsimp[P];rw[show b^h=b^(h-1)*b by rw[←pow_succ,show h-1+1=h by omega]];ring]
    exact hE
  have hM':((h-1)+1)*b^((h-1)+1) ≤ H-h:=by rw[show h-1+1=h by omega];exact hM
  have hZ':z ≤ H-h+(h-1):=by rw[hL];exact hZ
  have hR:r  <  P:=by rw[←hr];exact Nat.mod_lt _ (pow_pos (by omega) _)
  by_cases hTop:j+1=K ∧ w+1=b
  · have E:=inverse_exact161 b (H-h) (b*t) (h-1) a z hb hM' ha hZ' hEq
    rw[hL,slot_top_gap161 b h K j r w hb hh hK hTop.1 hTop.2 hR] at E
    simpa only[slotBad161,hTop.1,hTop.2,true_and] using E
  · have E:=slot_margin161 b h K j r w hb hh hK hj hR hw hTop
    change z+(P-1) ≤ H-1 at E
    have E':z+(b^((h-1)+1)-1) ≤ H-h+(h-1):=by rw[show h-1+1=h by omega,hL];exact E
    have hGood:=inverse_margin159 b (H-h) (b*t) (h-1) a z hb ha E' hEq
    have hNot:¬slotBad161 b h K j r w a:=fun H=>hTop ⟨H.1,H.2.1⟩
    exact ⟨fun _=>hNot,fun _=>hGood⟩

private theorem good_slot_actual161 (b h K a j r w:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K) (hd:b∣h)
    (ha:a  <  b^(h-1)) (hj:j < K) (hr:wordCode b (h-1) a%b^h=r) (hw:w < b)
    (hGood:¬slotBad161 b h K j r w a):
    let H:=b^(h+1)*K
    let P:=b^h
    let t:=slotStart161 b h K j w a
    t ∈ actualFiber157 b h K (b*(P*j+r)) ∧
      prefixWord159 b (h-1) (H-h) (b*t)=a ∧
      rumorSeq b (H-h) (b*t) (h-1)=slotPrefix161 b h K j r w := by
  let H:=b^(h+1)*K
  let P:=b^h
  let z:=slotPrefix161 b h K j r w
  let t:=slotStart161 b h K j w a
  obtain ⟨hz,hx⟩:=(slot_valid161 b h K a j r w hb hh hK hd ha hj hr hw).mpr hGood
  change rumorSeq b (H-h) (b*t) (h-1)=z at hz
  change b*t  <  H-h at hx
  obtain ⟨_,hE⟩:=slot_affine161 b h K a j r w hb hh hK ha hj hr hw
  change z+H*a=P*t+wordCode b (h-1) a at hE
  obtain ⟨hM,hBig⟩:=aligned_size161 b h K hb hh hK
  change h*P ≤ H-h at hM
  change h  <  H at hBig
  have hL:H-h+(h-1)=H-1:=by omega
  have hEq:z+(H-h+(h-1)+1)*a=b^(h-1)*(b*t)+wordCode b (h-1) a:=by
    rw[hL,show H-1+1=H by omega,show b^(h-1)*(b*t)=P*t by
      dsimp[P];rw[show b^h=b^(h-1)*b by rw[←pow_succ,show h-1+1=h by omega]];ring]
    exact hE
  have hM':((h-1)+1)*b^((h-1)+1) ≤ H-h:=by rw[show h-1+1=h by omega];exact hM
  have hwA:=prefix_word_unique161 b (H-h) (b*t) (h-1) a z hb hM' ha hx hz hEq
  have hDiv:b∣H-h:=by
    apply Nat.dvd_sub _ hd
    exact ⟨P*K,by dsimp[H,P];rw[pow_succ'];ring⟩
  have ht:t  <  (H-h)/b:=by
    have E:b*((H-h)/b)=H-h:=Nat.mul_div_cancel' hDiv
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    rw[E];exact hx
  have hLast:rumorSeq b (H-h) (b*t) h=b*z%H:=by
    have E:rumorSeq b (H-h) (b*t) (h-1+1)=b*z%H:=by rw[rumorSeq,hz];congr 1;omega
    simpa only[show h-1+1=h by omega] using E
  have hR:r  <  P:=by rw[←hr];exact Nat.mod_lt _ (pow_pos (by omega) _)
  have hTarget:b*z%H=b*(P*j+r):=by
    change b*(P*(w*K+j)+r)%H=b*(P*j+r)
    rw[show H=b*(P*K) by dsimp[H,P];rw[pow_succ'];ring,Nat.mul_mod_mul_left]
    congr 1
    rw[show P*(w*K+j)+r=(P*j+r)+(P*K)*w by ring,Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    have J:=Nat.mul_le_mul_right P (show j+1 ≤ K by omega)
    nlinarith only[J,hR]
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,hLast.trans hTarget⟩,hwA,hz⟩

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

private def slotCoord161 (b h K t:ℕ):ℕ×ℕ:=
  (rumorSeq b (b^(h+1)*K-h) (b*t) (h-1)/(b^h*K),
    prefixWord159 b (h-1) (b^(h+1)*K-h) (b*t))

private theorem actual_slot161 (b h K j r t:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K) (hd:b∣h)
    (hj:j < K) (hr:r  <  b^h) (ht:t ∈ actualFiber157 b h K (b*(b^h*j+r))):
    let c:=slotCoord161 b h K t
    c ∈ goodSlots161 b h K j r ∧ t=slotStart161 b h K j c.1 c.2 := by
  classical
  let H:=b^(h+1)*K
  let P:=b^h
  let M:=H-h
  let a:=prefixWord159 b (h-1) M (b*t)
  let z:=rumorSeq b M (b*t) (h-1)
  let w:=z/(P*K)
  let D:=wordCode b (h-1) a
  let c:=D/P
  have hP:0  <  P:=pow_pos (by omega) _
  have hK0:0  <  K:=by omega
  have hPK:0  <  P*K:=Nat.mul_pos hP hK0
  have hH:H=b*(P*K):=by dsimp[H,P];rw[pow_succ'];ring
  have ht':t  <  M/b:=Finset.mem_range.mp (Finset.mem_filter.mp ht).1
  have hY:rumorSeq b M (b*t) h=b*(P*j+r):=(Finset.mem_filter.mp ht).2
  obtain ⟨ha,hz,hE,hF⟩:=aligned_prefix159 b h K t hb hh hK ht'
  change a  <  b^(h-1) at ha
  change z  <  H-1 at hz
  change z+H*a=P*t+D at hE
  have hW:w < b:=by
    apply (Nat.div_lt_iff_lt_mul hPK).mpr
    rw[←hH]
    omega
  have hWord:a ∈ wordFiber157 b h r:=aligned_word_mem159 b h K j r t hb hh hK hj hr ht
  have hR:D%P=r:=(Finset.mem_filter.mp hWord).2
  have hDC:r+P*c=D:=by
    have E:=Nat.mod_add_div D P
    rw[hR] at E;exact E
  have hBig:h  <  H:=(aligned_size161 b h K hb hh hK).2
  have hLast:rumorSeq b M (b*t) h=b*z%H:=by
    have I:rumorSeq b M (b*t) (h-1+1)=b*z%H:=by
      rw[rumorSeq];change b*z%(h-1+1+M)=b*z%H
      congr 1;dsimp[M];omega
    simpa only[show h-1+1=h by omega] using I
  rw[hY,hH,Nat.mul_mod_mul_left] at hLast
  have hRz:z%(P*K)=P*j+r:=(Nat.eq_of_mul_eq_mul_left (show 0 < b by omega) hLast).symm
  have hZ:z=slotPrefix161 b h K j r w:=by
    have E:=Nat.mod_add_div z (P*K)
    rw[hRz] at E
    change P*j+r+P*K*w=z at E
    change z=P*(w*K+j)+r
    nlinarith only[E]
  have hT:t+c=a*b*K+w*K+j:=by
    have E:P*(t+c)=P*(a*b*K+w*K+j):=by
      rw[hH,hZ] at hE
      change P*(w*K+j)+r+b*(P*K)*a=P*t+D at hE
      nlinarith only[hE,hDC]
    exact Nat.eq_of_mul_eq_mul_left hP E
  have hStart:t=slotStart161 b h K j w a:=by
    change t=a*b*K+w*K+j-c
    omega
  have hX:b*t  <  M:=by
    have J:=Nat.mul_lt_mul_of_pos_left ht' (by omega:0 < b)
    have I:=Nat.div_mul_le_self M b
    nlinarith only[J,I]
  have hGood:¬slotBad161 b h K j r w a:=by
    apply (slot_valid161 b h K a j r w hb hh hK hd ha hj hR hW).mp
    change rumorSeq b M (b*slotStart161 b h K j w a) (h-1)=slotPrefix161 b h K j r w ∧
      b*slotStart161 b h K j w a  <  M
    rw[←hStart]
    exact ⟨hZ,hX⟩
  change (w,a) ∈ goodSlots161 b h K j r ∧ t=slotStart161 b h K j w a
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hW,hWord⟩,hGood⟩,hStart⟩

theorem exact_good_slots161 (b h K j r:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K) (hd:b∣h)
    (hj:j < K) (hr:r  <  b^h):
    (actualFiber157 b h K (b*(b^h*j+r))).card=(goodSlots161 b h K j r).card := by
  classical
  let A:=actualFiber157 b h K (b*(b^h*j+r))
  let S:=goodSlots161 b h K j r
  let f:=slotCoord161 b h K
  let g:=fun z:ℕ×ℕ=>slotStart161 b h K j z.1 z.2
  have hF (t:ℕ)(ht:t ∈ A):f t ∈ S ∧ t=g (f t):=actual_slot161 b h K j r t hb hh hK hd hj hr ht
  have hFI:Set.InjOn f (↑A):=by
    intro t ht u hu hEq
    have E: t=g (f t):=(hF t ht).2
    have J:u=g (f u):=(hF u hu).2
    rw[hEq] at E
    exact E.trans J.symm
  have hG (z:ℕ×ℕ)(hz:z ∈ S):g z ∈ A ∧ f (g z)=z:=by
    obtain ⟨hmem,hGood⟩:=Finset.mem_filter.mp hz
    obtain ⟨hw,ha⟩:=Finset.mem_product.mp hmem
    have hw':z.1 < b:=Finset.mem_range.mp hw
    obtain ⟨ha',hr'⟩:=Finset.mem_filter.mp ha
    obtain ⟨hT,hA,hZ⟩:=good_slot_actual161 b h K z.2 j r z.1 hb hh hK hd
      (Finset.mem_range.mp ha') hj hr' hw' hGood
    change g z ∈ A at hT
    refine ⟨hT,Prod.ext ?_ ?_⟩
    · change rumorSeq b (b^(h+1)*K-h) (b*g z) (h-1)/(b^h*K)=z.1
      change rumorSeq b (b^(h+1)*K-h) (b*g z) (h-1)=slotPrefix161 b h K j r z.1 at hZ
      rw[hZ]
      dsimp[slotPrefix161]
      rw[show b^h*(z.1*K+j)+r=(b^h*K)*z.1+(b^h*j+r) by ring,
        Nat.mul_add_div (Nat.mul_pos (pow_pos (by omega:0 < b) _) (by omega:0 < K))]
      have H:b^h*j+r < b^h*K:=by
        have I:=Nat.mul_le_mul_right (b^h) (show j+1 ≤ K by omega)
        nlinarith only[I,hr]
      rw[Nat.div_eq_of_lt H,add_zero]
    · exact hA
  have hGI:Set.InjOn g (↑S):=by
    intro z hz w hw hEq
    have E:=congrArg f hEq
    rw[(hG z hz).2,(hG w hw).2] at E
    exact E
  exact Nat.le_antisymm (Finset.card_le_card_of_injOn f (fun t ht=>(hF t ht).1) hFI)
    (Finset.card_le_card_of_injOn g (fun z hz=>(hG z hz).1) hGI)

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

private noncomputable def badSlots161 (b h K j r:ℕ):Finset (ℕ×ℕ):=by
  classical
  exact ((Finset.range b).product (wordFiber157 b h r)).filter
    (fun z=>slotBad161 b h K j r z.1 z.2)

private theorem bad_slots_card161 (b h K j r:ℕ) (hb:0  <  b):
    (badSlots161 b h K j r).card=if j+1=K then (badWordFiber161 b h r).card else 0 := by
  classical
  by_cases hj:j+1=K
  · rw[if_pos hj]
    have E:badSlots161 b h K j r=({b-1}:Finset ℕ).product (badWordFiber161 b h r):=by
      ext z
      constructor
      · intro H
        obtain ⟨hMem,hBad⟩:=Finset.mem_filter.mp H
        obtain ⟨hw,ha⟩:=Finset.mem_product.mp hMem
        have hw':z.1 < b:=Finset.mem_range.mp hw
        have hd:z.1+1=b:=hBad.2.1
        exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr (by omega),Finset.mem_filter.mpr ⟨ha,hBad.2.2⟩⟩
      · intro H
        obtain ⟨hw,ha⟩:=Finset.mem_product.mp H
        have hw':z.1=b-1:=Finset.mem_singleton.mp hw
        obtain ⟨ha',hBad⟩:=Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),ha'⟩,hj,by omega,hBad⟩
    rw[E]
    change (({b-1}:Finset ℕ) ×ˢ badWordFiber161 b h r).card=_
    rw[Finset.card_product,Finset.card_singleton,one_mul]
  · rw[if_neg hj]
    have E:badSlots161 b h K j r=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hj (Finset.mem_filter.mp hz).2.1
    rw[E,Finset.card_empty]

theorem exact_fiber_count161 (b h K j r:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K) (hd:b∣h)
    (hj:j < K) (hr:r  <  b^h):
    (actualFiber157 b h K (b*(b^h*j+r))).card+
      (if j+1=K then (badWordFiber161 b h r).card else 0)=b*(wordFiber157 b h r).card := by
  classical
  let S:Finset (ℕ×ℕ):=(Finset.range b).product (wordFiber157 b h r)
  have E:=Finset.card_filter_add_card_filter_not (s:=S) (fun z=>slotBad161 b h K j r z.1 z.2)
  change (badSlots161 b h K j r).card+(goodSlots161 b h K j r).card=S.card at E
  rw[bad_slots_card161 b h K j r (by omega),←exact_good_slots161 b h K j r hb hh hK hd hj hr] at E
  change _=((Finset.range b) ×ˢ wordFiber157 b h r).card at E
  rw[Finset.card_product,Finset.card_range] at E
  omega

theorem exact_top_deficit161 (b h K r:ℕ) (hb:1  <  b) (hh:0  <  h) (hK:h ≤ K) (hd:b∣h) (hr:r  <  b^h):
    gridDeficit159 b h K (b*(b^h*(K-1)+r))=(badWordFiber161 b h r).card := by
  have E:=exact_fiber_count161 b h K (K-1) r hb hh hK hd (by omega) hr
  rw[if_pos (by omega:K-1+1=K)] at E
  unfold gridDeficit159
  rw[grid_capacity_formula159 b h K (K-1) r (by omega) hr]
  omega

private noncomputable def badWords161 (b h:ℕ):Finset ℕ:=by
  classical
  exact (Finset.range (b^(h-1))).filter
    (fun a=>boundaryBad161 b (h-1) a (b^h-1-wordCode b (h-1) a%b^h))

private theorem bad_word_partition161 (b h:ℕ):
    (badWords161 b h).card=∑ r ∈ wordResidues b h,(badWordFiber161 b h r).card := by
  classical
  let S:=badWords161 b h
  let f:=fun a:ℕ=>wordCode b (h-1) a%b^h
  have M:Set.MapsTo f (↑S) (↑(wordResidues b h)):=by
    intro a ha
    exact Finset.mem_image.mpr ⟨a,(Finset.mem_filter.mp ha).1,rfl⟩
  have E:=Finset.card_eq_sum_card_fiberwise M
  change S.card=∑ r ∈ wordResidues b h,(S.filter (fun a=>f a=r)).card at E
  rw[E]
  apply Finset.sum_congr rfl
  intro r hr
  congr 1
  ext a
  dsimp[S,badWords161,badWordFiber161,wordFiber157,f]
  simp only[Finset.mem_filter]
  constructor
  · rintro ⟨⟨hA,hBad⟩,hR⟩
    rw[hR] at hBad
    exact ⟨⟨hA,hR⟩,hBad⟩
  · rintro ⟨⟨hA,hR⟩,hBad⟩
    rw[←hR] at hBad
    exact ⟨⟨hA,hBad⟩,hR⟩

theorem bad_word_count161 (b h:ℕ) (hb:1  <  b) (hh:0  <  h) (hd:b∣h):
    (badWords161 b h).card=h/b := by
  classical
  let F:=fun r:ℕ=>b*(b^h*(h-1)+r)
  have hInj:Set.InjOn F (↑(wordResidues b h)):=by
    intro r hr s hs hEq
    have E:=Nat.eq_of_mul_eq_mul_left (show 0 < b by omega) hEq
    change b^h*(h-1)+r=b^h*(h-1)+s at E
    omega
  have E:=top_band_deficit159 b h h hb hh le_rfl hd
  change ∑ y ∈ (wordResidues b h).image F,gridDeficit159 b h h y=h/b at E
  rw[Finset.sum_image hInj] at E
  have Q:∀ r ∈ wordResidues b h,gridDeficit159 b h h (F r)=(badWordFiber161 b h r).card:=by
    intro r hr
    exact exact_top_deficit161 b h h r hb hh le_rfl hd (residue_bound157 b h r (by omega) hr)
  rw[Finset.sum_congr rfl Q] at E
  rw[bad_word_partition161]
  exact E

theorem bad_word_mem161 (b h a:ℕ) (hb:1  <  b):
    a ∈ badWords161 b h↔a < b^(h-1) ∧
      ∃ l ≤ h-1,a%b^l=b^l-1 ∧ b^h-1-wordCode b (h-1) a%b^h=maximalGap161 b l := by
  classical
  unfold badWords161
  rw[Finset.mem_filter,Finset.mem_range,boundary_criterion161 b (h-1) a _ hb]

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

/-- Increasing a word by one raises its weighted code by at least the
geometric carry of any suffix consisting of maximal digits. -/
theorem carry_lower177 (b k a l:ℕ)(hb:1 < b)(hl:l≤k)(ha:a+1 < b^k)
    (hr:a%b^l=b^l-1):
    wordCode b k a+maximalGap161 b l+1≤wordCode b k (a+1) := by
  induction k generalizing a l with
  | zero=>simp at ha
  | succ k ih=>
    let q:=a/b
    let r:=a%b
    have hb0:0 < b:=by omega
    have hR:r < b:=Nat.mod_lt _ hb0
    have hA:a=b*q+r:=by dsimp[q,r];have E:=Nat.mod_add_div a b;omega
    have hSmall:a < b^(k+1):=by omega
    have hCode:=low_code159 b k a hb hSmall
    have hCode':=low_code159 b k (a+1) hb ha
    change wordCode b (k+1) a=r+b*(wordCode b k q+q) at hCode
    by_cases hCarry:r+1=b
    · have hNext:a+1=b*(q+1):=by nlinarith only[hA,hCarry]
      have hQ:q+1 < b^k:=by
        have E:b*(q+1) < b*b^k:=by rw[←hNext,←pow_succ'];exact ha
        exact Nat.lt_of_mul_lt_mul_left E
      have hd:(a+1)/b=q+1:=by rw[hNext,Nat.mul_comm b (q+1),Nat.mul_div_left _ hb0]
      have hm:(a+1)%b=0:=by rw[hNext,Nat.mul_mod_right]
      rw[hd,hm,zero_add] at hCode'
      rw[hCode,hCode']
      cases l with
      |zero=>
        have I:=ih q 0 (by omega) hQ (by simp [Nat.mod_one])
        simp only[maximalGap161] at I ⊢
        have J:=Nat.mul_le_mul_left b I
        nlinarith only[J,hCarry]
      |succ l=>
        obtain ⟨_,hRem⟩:=(max_remainder161 b a l hb).mp hr
        change q%b^l=b^l-1 at hRem
        have I:=ih q l (by omega) hQ hRem
        have J:=Nat.mul_le_mul_left b I
        simp only[maximalGap161]
        nlinarith only[J,hCarry]
    · have hR1:r+1 < b:=by omega
      have hL:l=0:=by
        cases l with
        |zero=>rfl
        |succ l=>
          have E: a%b=b-1:=(max_remainder161 b a l hb).mp hr |>.1
          change r=b-1 at E
          omega
      have hNext:a+1=b*q+(r+1):=by omega
      have hd:(a+1)/b=q:=by
        rw[hNext,Nat.mul_add_div hb0,Nat.div_eq_of_lt hR1,add_zero]
      have hm:(a+1)%b=r+1:=by
        rw[hNext,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hR1]
      rw[hCode,hCode',hd,hm,hL,maximalGap161]
      omega

private theorem word_mono177 (b k a c:ℕ)(hb:1 < b)(hac:a≤c)(hc:c < b^k):
    wordCode b k a≤wordCode b k c:=by
  induction c generalizing a with
  | zero=>
    have E:a=0:=by omega
    rw[E]
  | succ c ih=>
    by_cases he:a=c+1
    · rw[he]
    · have H:=ih a (by omega) (by omega)
      have J:=carry_lower177 b k c 0 hb (by omega) hc (by simp [Nat.mod_one])
      exact H.trans (by omega)

private theorem word_zero177 (b k:ℕ)(_hb:0 < b):wordCode b k 0=0:=by
  induction k with
  |zero=>rfl
  |succ k ih=>simp[wordCode,ih]

private theorem word_pad177 (b k a:ℕ)(ha:a < b^k):
    wordCode b (k+1) a=wordCode b k a:=by
  rw[wordCode,Nat.mod_eq_of_lt ha,Nat.div_eq_of_lt ha,zero_mul,zero_mul,add_zero]

private theorem word_limit177 (b k:ℕ)(hb:0 < b):
    wordCode b (k+1) (b^k)=(k+1)*b^k:=by
  rw[wordCode,Nat.mod_self,Nat.div_self (pow_pos hb _),word_zero177 b k hb,one_mul,zero_add]

private def crossingQ177 (b h a:ℕ):ℕ:=wordCode b h a/b^h

private def crossingWords177 (b h:ℕ):Finset ℕ:=
    (Finset.range (b^(h-1))).filter (fun a=>crossingQ177 b h a < crossingQ177 b h (a+1))

private theorem endpoint_quotient177 (b h:ℕ)(hb:1 < b)(hh:0 < h)(hd:b∣h):
    crossingQ177 b h (b^(h-1))=h/b:=by
  have hH:h-1+1=h:=by omega
  have E:=word_limit177 b (h-1) (by omega)
  rw[hH] at E
  unfold crossingQ177
  rw[E]
  have hPow:b^h=b*b^(h-1):=by rw[←pow_succ' b (h-1),hH]
  have hMul:h*b^(h-1)=(b*b^(h-1))*(h/b):=by
    have I:=Nat.div_mul_cancel hd
    nlinarith only[congrArg (fun z:ℕ=>z*b^(h-1)) I]
  rw[hPow,hMul,Nat.mul_comm (b*b^(h-1)) (h/b),Nat.mul_div_left _ (Nat.mul_pos (by omega) (pow_pos (by omega) _))]

private theorem crossing_mono177 (b h a c:ℕ)(hb:1 < b)(hac:a≤c)(hc:c < b^h):
    crossingQ177 b h a≤crossingQ177 b h c:=
  Nat.div_le_div_right (word_mono177 b h a c hb hac hc)

private theorem hpow_lt177 (b h:ℕ)(hb:1 < b)(hh:0 < h):b^(h-1) < b^h:=by
  have hP:0 < b^(h-1):=pow_pos (by omega) _
  calc
    b^(h-1) < b^(h-1)*b := by simpa using Nat.mul_lt_mul_of_pos_left hb hP
    _=b^h:=by rw[←pow_succ,show h-1+1=h by omega]

private theorem bad_is_crossing177 (b h a:ℕ)(hb:1 < b)(hh:0 < h)
    (ha:a ∈ badWords161 b h):a ∈ crossingWords177 b h:=by
  obtain ⟨hr,l,hl,hR,hGap⟩:=(bad_word_mem161 b h a hb).mp ha
  have hH:h-1+1=h:=by omega
  have hA:a+1 < b^h:=(show a+1≤b^(h-1) by omega).trans_lt (hpow_lt177 b h hb hh)
  have hC:=carry_lower177 b h a l hb (by omega) hA hR
  have hPad:=word_pad177 b (h-1) a hr
  rw[hH] at hPad
  let P:=b^h
  let X:=wordCode b h a
  let q:=X/P
  let r:=X%P
  have hP:0 < P:=pow_pos (by omega) _
  have hRem:r < P:=Nat.mod_lt _ hP
  have hEq:r+maximalGap161 b l+1=P:=by
    rw[←hPad] at hGap
    change P-1-r=maximalGap161 b l at hGap
    omega
  have hDiv:r+P*q=X:=Nat.mod_add_div _ _
  have H:P*(q+1)≤wordCode b h (a+1):=by
    change X+maximalGap161 b l+1≤wordCode b h (a+1) at hC
    nlinarith only[hDiv,hEq,hC]
  have H':q+1≤wordCode b h (a+1)/P:=(Nat.le_div_iff_mul_le hP).mpr (by nlinarith only[H])
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr hr,?_⟩
  change q < wordCode b h (a+1)/P
  omega

private theorem crossing_inj177 (b h:ℕ)(hb:1 < b)(hh:0 < h):
    Set.InjOn (crossingQ177 b h) ↑(crossingWords177 b h):=by
  intro a ha c hc hEq
  have ha':a < b^(h-1):=Finset.mem_range.mp (Finset.mem_filter.mp ha).1
  have hc':c < b^(h-1):=Finset.mem_range.mp (Finset.mem_filter.mp hc).1
  have haCross:crossingQ177 b h a < crossingQ177 b h (a+1):=(Finset.mem_filter.mp ha).2
  have hcCross:crossingQ177 b h c < crossingQ177 b h (c+1):=(Finset.mem_filter.mp hc).2
  rcases lt_trichotomy a c with hlt|heq|hgt
  · have H:=crossing_mono177 b h (a+1) c hb (by omega) (hc'.trans (hpow_lt177 b h hb hh))
    omega
  · exact heq
  · have H:=crossing_mono177 b h (c+1) a hb (by omega) (ha'.trans (hpow_lt177 b h hb hh))
    omega

private theorem crossing_maps177 (b h:ℕ)(hb:1 < b)(hh:0 < h)(hd:b∣h):
    Set.MapsTo (crossingQ177 b h) ↑(crossingWords177 b h) ↑(Finset.range (h/b)):=by
  intro a ha
  have ha':a < b^(h-1):=Finset.mem_range.mp (Finset.mem_filter.mp ha).1
  have haCross:crossingQ177 b h a < crossingQ177 b h (a+1):=(Finset.mem_filter.mp ha).2
  have H:=crossing_mono177 b h (a+1) (b^(h-1)) hb (by omega) (hpow_lt177 b h hb hh)
  rw[endpoint_quotient177 b h hb hh hd] at H
  exact Finset.mem_range.mpr (haCross.trans_le H)

/-- The exponentially defined bad-word filter equals exactly the jump
locations of a monotone quotient of the weighted code. -/
theorem bad_crossing177 (b h:ℕ)(hb:1 < b)(hh:0 < h)(hd:b∣h):
    badWords161 b h=crossingWords177 b h:=by
  apply Finset.eq_of_subset_of_card_le (fun a ha=>bad_is_crossing177 b h a hb hh ha)
  have H:=Finset.card_le_card_of_injOn (crossingQ177 b h)
    (crossing_maps177 b h hb hh hd) (crossing_inj177 b h hb hh)
  rw[Finset.card_range] at H
  rwa[bad_word_count161 b h hb hh hd]

/-- Every threshold below the final quotient has exactly one crossing.
This characterizes each word by a monotone integer search instead of
scanning b^(h−1) words. -/
theorem crossing_unique177 (b h q:ℕ)(hb:1 < b)(hh:0 < h)(hd:b∣h)(hq:q < h/b):
    ∃! a:ℕ,a ∈ badWords161 b h ∧ crossingQ177 b h a=q:=by
  classical
  rw[bad_crossing177 b h hb hh hd]
  have hInj:=crossing_inj177 b h hb hh
  have hMap:=crossing_maps177 b h hb hh hd
  have hSub:(crossingWords177 b h).image (crossingQ177 b h)⊆Finset.range (h/b):=by
    intro x hx
    obtain ⟨a,ha,ha'⟩:=Finset.mem_image.mp hx
    rw[←ha'];exact hMap ha
  have hCard:(crossingWords177 b h).card=h/b:=by
    rw[←bad_crossing177 b h hb hh hd,bad_word_count161 b h hb hh hd]
  have hEq:(crossingWords177 b h).image (crossingQ177 b h)=Finset.range (h/b):=by
    apply Finset.eq_of_subset_of_card_le hSub
    rw[Finset.card_image_of_injOn hInj,hCard,Finset.card_range]
  have hMem:q ∈ (crossingWords177 b h).image (crossingQ177 b h):=by rw[hEq];exact Finset.mem_range.mpr hq
  obtain ⟨a,ha,he⟩:=Finset.mem_image.mp hMem
  exact ⟨a,⟨ha,he⟩,fun c hc=>hInj hc.1 ha (hc.2.trans he.symm)⟩

end PrimeImage155

namespace PrimeImage155

/-- Binary search for the predecessor of an integer quotient threshold.
The fuel is logarithmic in the size of the code domain. -/
private def searchThreshold177 (b h q:ℕ):ℕ→ℕ→ℕ→ℕ
  | 0,lo,_=>lo
  | f+1,lo,hi=>
    if hi≤lo+1 then lo else
      let m:=(lo+hi)/2
      if crossingQ177 b h m≤q then searchThreshold177 b h q f m hi
      else searchThreshold177 b h q f lo m

private theorem search_spec177 (b h q f lo hi:ℕ)
    (hlo:lo < hi)(hLo:crossingQ177 b h lo≤q)(hHi:q < crossingQ177 b h hi)
    (hSize:hi-lo≤2^f):
    let a:=searchThreshold177 b h q f lo hi
    lo≤a ∧ a < hi ∧ crossingQ177 b h a≤q ∧ q < crossingQ177 b h (a+1):=by
  induction f generalizing lo hi with
  |zero=>
    have he:lo+1=hi:=by norm_num at hSize;omega
    simp only[searchThreshold177]
    exact ⟨le_rfl,hlo,hLo,by rwa[he]⟩
  |succ f ih=>
    rw[searchThreshold177]
    split
    · rename_i hClose
      have he:lo+1=hi:=by omega
      exact ⟨le_rfl,hlo,hLo,by rwa[he]⟩
    · rename_i hNot
      dsimp only
      let m:=(lo+hi)/2
      have hm1:lo < m:=by dsimp[m];omega
      have hm2:m < hi:=by dsimp[m];omega
      have hSize':hi-lo≤2*2^f:=by rw[pow_succ,mul_comm] at hSize;exact hSize
      have hLeft:m-lo≤2^f:=by dsimp[m];omega
      have hRight:hi-m≤2^f:=by dsimp[m];omega
      change let a:=if crossingQ177 b h m≤q then searchThreshold177 b h q f m hi else searchThreshold177 b h q f lo m
        lo≤a ∧ a < hi ∧ crossingQ177 b h a≤q ∧ q < crossingQ177 b h (a+1)
      split
      · rename_i hMid
        obtain ⟨h1,h2,h3,h4⟩:=ih m hi hm2 hMid hHi hRight
        exact ⟨hm1.le.trans h1,h2,h3,h4⟩
      · rename_i hMid
        have hMid':q < crossingQ177 b h m:=by omega
        obtain ⟨h1,h2,h3,h4⟩:=ih lo m hm1 hLo hMid' hLeft
        exact ⟨h1,h2.trans hm2,h3,h4⟩

private def thresholdWord177 (b h q:ℕ):ℕ:=
    searchThreshold177 b h q (Nat.clog 2 (b^(h-1))) 0 (b^(h-1))

/-- The executable binary search finds the unique bad word at q. -/
theorem threshold_word177 (b h q:ℕ)(hb:1 < b)(hh:0 < h)(hd:b∣h)(hq:q < h/b):
    thresholdWord177 b h q∈badWords161 b h ∧ crossingQ177 b h (thresholdWord177 b h q)=q:=by
  have hN:0 < b^(h-1):=pow_pos (by omega) _
  have h0:crossingQ177 b h 0≤q:=by simp[crossingQ177,word_zero177 b h (by omega)]
  have hHi:q < crossingQ177 b h (b^(h-1)):=by rwa[endpoint_quotient177 b h hb hh hd]
  have hSize:b^(h-1)-0≤2^Nat.clog 2 (b^(h-1)):=by
    simpa using Nat.le_pow_clog (by decide:1 < (2:ℕ)) (b^(h-1))
  obtain ⟨_,hA,hLow,hHigh⟩:=search_spec177 b h q _ 0 _ hN h0 hHi hSize
  change thresholdWord177 b h q < b^(h-1) at hA
  change crossingQ177 b h (thresholdWord177 b h q)≤q at hLow
  change q < crossingQ177 b h (thresholdWord177 b h q+1) at hHigh
  let a:=thresholdWord177 b h q
  have ha:a∈crossingWords177 b h:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hA,hLow.trans_lt hHigh⟩
  have ha':a∈badWords161 b h:=by rwa[bad_crossing177 b h hb hh hd]
  obtain ⟨w,⟨hw,hW⟩,_⟩:=crossing_unique177 b h q hb hh hd hq
  rw[bad_crossing177 b h hb hh hd] at hw
  have hw':w < b^(h-1):=Finset.mem_range.mp (Finset.mem_filter.mp hw).1
  have hwC:crossingQ177 b h w < crossingQ177 b h (w+1):=(Finset.mem_filter.mp hw).2
  have he:a=w:=by
    rcases lt_trichotomy a w with hj|hj|hj
    · have H:=crossing_mono177 b h (a+1) w hb (by omega) (hw'.trans (hpow_lt177 b h hb hh))
      change q < crossingQ177 b h (a+1) at hHigh
      omega
    · exact hj
    · have H:=crossing_mono177 b h (w+1) a hb (by omega) (hA.trans (hpow_lt177 b h hb hh))
      change crossingQ177 b h a≤q at hLow
      omega
  refine ⟨ha',?_⟩
  change crossingQ177 b h a=q
  rw[he,hW]

/-- All bad words are obtained by exactly h/b binary searches. -/
theorem bad_words_threshold177 (b h:ℕ)(hb:1 < b)(hh:0 < h)(hd:b∣h):
    badWords161 b h=(Finset.range (h/b)).image (thresholdWord177 b h):=by
  classical
  ext a
  constructor
  · intro ha
    have hC:a∈crossingWords177 b h:=by rwa[←bad_crossing177 b h hb hh hd]
    have hq:crossingQ177 b h a < h/b:=Finset.mem_range.mp (crossing_maps177 b h hb hh hd hC)
    obtain ⟨_,hw⟩:=threshold_word177 b h (crossingQ177 b h a) hb hh hd hq
    have hT:thresholdWord177 b h (crossingQ177 b h a)∈crossingWords177 b h:=by
      rw[←bad_crossing177 b h hb hh hd]
      exact (threshold_word177 b h _ hb hh hd hq).1
    have he:=crossing_inj177 b h hb hh hT hC hw
    exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr hq,he⟩
  · intro ha
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp ha
    exact (threshold_word177 b h q hb hh hd (Finset.mem_range.mp hq)).1

end PrimeImage155

namespace PrimeImage155
open OMA.S_oeis_a177356 (rumorSeq)

/-- The exact exceptional endpoints from monotone crossings only. -/
private def crossingEndpoints177 (b h K:ℕ):Finset ℕ:=
    (crossingWords177 b h).image (fun a=>b*(b^h*(K-1)+wordCode b (h-1) a%b^h))

/-- Exact, not merely a geometric superset: a terminal grid point has a
multiplicity deficit iff it is one of the crossing endpoints. -/
theorem crossing_deficit177 (b h K y:ℕ)(hb:1 < b)(hh:0 < h)(hK:h≤K)(hd:b∣h)
    (hy:y∈terminalGrid b h K):
    0 < gridDeficit159 b h K y↔y∈crossingEndpoints177 b h K:=by
  classical
  constructor
  · intro hDef
    obtain ⟨r,hr,hEq⟩:=deficit_top_band159 b h K y hb hh hK hd hy hDef
    have hr':r < b^h:=residue_bound157 b h r (by omega) hr
    rw[hEq,exact_top_deficit161 b h K r hb hh hK hd hr'] at hDef
    obtain ⟨a,ha⟩:=Finset.card_pos.mp hDef
    obtain ⟨hF,hBad⟩:=Finset.mem_filter.mp ha
    obtain ⟨hRange,hR⟩:=Finset.mem_filter.mp hF
    have hB:a ∈ badWords161 b h:=by
      apply Finset.mem_filter.mpr
      refine ⟨hRange,?_⟩
      rw[hR];exact hBad
    rw[bad_crossing177 b h hb hh hd] at hB
    apply Finset.mem_image.mpr
    exact ⟨a,hB,by rw[hR,←hEq]⟩
  · intro hEnd
    obtain ⟨a,ha,hEq⟩:=Finset.mem_image.mp hEnd
    rw[←bad_crossing177 b h hb hh hd] at ha
    obtain ⟨hRange,hBad⟩:=Finset.mem_filter.mp ha
    let r:=wordCode b (h-1) a%b^h
    have hr:r < b^h:=Nat.mod_lt _ (pow_pos (by omega) _)
    have hMem:a∈badWordFiber161 b h r:=by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_filter.mpr ⟨hRange,rfl⟩,hBad⟩
    rw[←hEq,exact_top_deficit161 b h K r hb hh hK hd hr]
    exact Finset.card_pos.mpr ⟨a,hMem⟩

/-- There are at most h/b exceptional grid endpoints. The exact
crossing list can be constructed by h/b threshold searches. -/
theorem crossing_endpoint_count177 (b h K:ℕ)(hb:1 < b)(hh:0 < h)(hd:b∣h):
    (crossingEndpoints177 b h K).card≤h/b:=by
  unfold crossingEndpoints177
  have H:=Finset.card_image_le (s:=crossingWords177 b h)
    (f:=fun a=>b*(b^h*(K-1)+wordCode b (h-1) a%b^h))
  have hCard:(crossingWords177 b h).card=h/b:=by
    rw[←bad_crossing177 b h hb hh hd,bad_word_count161 b h hb hh hd]
  exact H.trans_eq hCard

/-- Polynomial-size list of exact endpoints, computed without inspecting
any of the b^(h−1) nominal quotient words. -/
private def thresholdEndpoints177 (b h K:ℕ):Finset ℕ:=
    (Finset.range (h/b)).image (fun q=>b*(b^h*(K-1)+wordCode b (h-1) (thresholdWord177 b h q)%b^h))

theorem threshold_endpoints177 (b h K:ℕ)(hb:1 < b)(hh:0 < h)(hd:b∣h):
    crossingEndpoints177 b h K=thresholdEndpoints177 b h K:=by
  unfold crossingEndpoints177 thresholdEndpoints177
  rw[←bad_crossing177 b h hb hh hd,bad_words_threshold177 b h hb hh hd,Finset.image_image]
  rfl

/-- The same short list also recovers the exact multiplicity deficit,
not just the set of grid points with a positive deficit. -/
theorem threshold_multiplicity177 (b h K r:ℕ)(hb:1 < b)(hh:0 < h)(hK:h≤K)(hd:b∣h)(hr:r < b^h):
    gridDeficit159 b h K (b*(b^h*(K-1)+r))=
      ((Finset.range (h/b)).filter (fun q=>wordCode b (h-1) (thresholdWord177 b h q)%b^h=r)).card:=by
  classical
  let S:Finset ℕ:=(Finset.range (h/b)).filter (fun q=>wordCode b (h-1) (thresholdWord177 b h q)%b^h=r)
  have hSet:S.image (thresholdWord177 b h)=badWordFiber161 b h r:=by
    ext a
    constructor
    · intro ha
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp ha
      obtain ⟨hq0,hR⟩:=Finset.mem_filter.mp hq
      have hBad:thresholdWord177 b h q∈badWords161 b h:=(threshold_word177 b h q hb hh hd (Finset.mem_range.mp hq0)).1
      obtain ⟨hRange,hB⟩:=Finset.mem_filter.mp hBad
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hRange,hR⟩,by rwa[hR] at hB⟩
    · intro ha
      obtain ⟨hF,hBad⟩:=Finset.mem_filter.mp ha
      obtain ⟨hRange,hR⟩:=Finset.mem_filter.mp hF
      have hB:a∈badWords161 b h:=by
        apply Finset.mem_filter.mpr
        exact ⟨hRange,by rwa[hR]⟩
      rw[bad_words_threshold177 b h hb hh hd] at hB
      obtain ⟨q,hq,he⟩:=Finset.mem_image.mp hB
      exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,by rwa[he]⟩,he⟩
  have hInj:Set.InjOn (thresholdWord177 b h) ↑S:=by
    intro q hq q' hq' he
    have H:crossingQ177 b h (thresholdWord177 b h q)=q:=(threshold_word177 b h q hb hh hd (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)).2
    have J:crossingQ177 b h (thresholdWord177 b h q')=q':=(threshold_word177 b h q' hb hh hd (Finset.mem_range.mp (Finset.mem_filter.mp hq').1)).2
    rw[he,J] at H
    exact H.symm
  rw[exact_top_deficit161 b h K r hb hh hK hd hr,←hSet,Finset.card_image_of_injOn hInj]

/-- A direct MSB-first decoder. Each recursive step chooses exactly one
digit and carries the unused code budget to the next position. -/
private def greedyCode180 (b:ℕ):ℕ→ℕ→ℕ×ℕ
  | 0,T=>(0,T)
  | k+1,T=>
    let P:=b^k
    let W:=(k+1)*P
    let d:=min (b-1) (T/W)
    let v:=greedyCode180 b k (T-d*W)
    (d*P+v.1,v.2)

/-- The decoder returns the unique maximal feasible word, and its exact
nonnegative slack. No approximation or binary-search invariant is needed. -/
theorem greedy_spec180 (b k T:ℕ)(hb:1 < b):
    let v:=greedyCode180 b k T
    v.1 < b^k ∧ wordCode b k v.1+v.2=T ∧
      ∀ a:ℕ,a < b^k → wordCode b k a≤T → a≤v.1:=by
  induction k generalizing T with
  |zero=>
    simp only[greedyCode180,pow_zero,wordCode,zero_add]
    refine ⟨by decide,trivial,?_⟩
    intro a ha _
    omega
  |succ k ih=>
    let P:=b^k
    let W:=(k+1)*P
    let d:=min (b-1) (T/W)
    let v:=greedyCode180 b k (T-d*W)
    have hP:0 < P:=pow_pos (by omega) _
    have hW:0 < W:=by dsimp[W];positivity
    have hd:d < b:=by dsimp[d];have E:=min_le_left (b-1) (T/W);omega
    have hDT:d*W≤T:=(Nat.le_div_iff_mul_le hW).mp (min_le_right _ _)
    obtain ⟨hv,hCode,hMax⟩:=ih (T-d*W)
    change v.1 < P at hv
    change wordCode b k v.1+v.2=T-d*W at hCode
    change ∀ a:ℕ,a<P→wordCode b k a≤T-d*W→a≤v.1 at hMax
    have hV:d*P+v.1 < b^(k+1):=by
      rw[pow_succ]
      have I:=Nat.mul_le_mul_right P (show d+1≤b by omega)
      dsimp[P] at hv I ⊢
      nlinarith only[hv,I]
    have hR:wordCode b (k+1) (d*P+v.1)=wordCode b k v.1+d*W:=by
      dsimp[P,W] at *
      rw[res_add_digit b k d v.1 (by omega) hv]
      ring
    change d*P+v.1 < b^(k+1) ∧ wordCode b (k+1) (d*P+v.1)+v.2=T ∧
      ∀ a:ℕ,a < b^(k+1)→wordCode b (k+1) a≤T→a≤d*P+v.1
    refine ⟨hV,by rw[hR];omega,?_⟩
    intro a ha hA
    let e:=a/P
    let c:=a%P
    have hc:c < P:=Nat.mod_lt _ hP
    have he:e < b:=by apply (Nat.div_lt_iff_lt_mul hP).mpr;dsimp[P];simpa[pow_succ,mul_comm] using ha
    have hAC:a=e*P+c:=by
      have E:=Nat.mod_add_div a P
      dsimp[e,c];nlinarith only[E]
    have hE:wordCode b (k+1) a=wordCode b k c+e*W:=by
      rw[hAC]
      dsimp[W,P] at *
      rw[res_add_digit b k e c (by omega) hc]
      ring
    have heT:e*W≤T:=by omega
    have hed:e≤d:=le_min (by omega) ((Nat.le_div_iff_mul_le hW).mpr heT)
    by_cases hEq:e=d
    · have hC:wordCode b k c≤T-d*W:=by rw[hEq] at hE;omega
      have hLower:=hMax c hc hC
      rw[hAC,hEq];omega
    · have I:=Nat.mul_le_mul_right P (show e+1≤d by omega)
      nlinarith only[hAC,hc,I]

/-- At the q-th aligned-grid threshold, decode (q+1)P−1 directly. -/
private def greedyThreshold180 (b h q:ℕ):ℕ×ℕ:=
    greedyCode180 b (h-1) ((q+1)*b^h-1)

theorem greedy_threshold180 (b h q:ℕ)(hb:1 < b)(hh:0 < h)(hd:b∣h)(hq:q < h/b):
    let v:=greedyThreshold180 b h q
    v.1=thresholdWord177 b h q ∧
    wordCode b (h-1) v.1%b^h+v.2=b^h-1 ∧
    ∃ l≤h-1,v.1%b^l=b^l-1 ∧ v.2=maximalGap161 b l:=by
  classical
  dsimp only
  let P:=b^h
  let T:=(q+1)*P-1
  let v:=greedyThreshold180 b h q
  let a:=thresholdWord177 b h q
  have hP:0 < P:=pow_pos (by omega) _
  have hT: T+1=(q+1)*P:=by dsimp[T];have H:=Nat.mul_pos (by omega:0<q+1) hP;omega
  obtain ⟨hv,hCode,hMax⟩:=greedy_spec180 b (h-1) T hb
  change v.1 < b^(h-1) at hv
  change wordCode b (h-1) v.1+v.2=T at hCode
  change ∀ c:ℕ,c < b^(h-1)→wordCode b (h-1) c≤T→c≤v.1 at hMax
  obtain ⟨ha,hQ⟩:=threshold_word177 b h q hb hh hd hq
  change a∈badWords161 b h at ha
  change crossingQ177 b h a=q at hQ
  have haR:a < b^(h-1):=Finset.mem_range.mp (Finset.mem_filter.mp ha).1
  have hPad:=word_pad177 b (h-1) a haR
  rw[show h-1+1=h by omega] at hPad
  have hQ':wordCode b (h-1) a/P=q:=by unfold crossingQ177 at hQ;rw[hPad] at hQ;exact hQ
  have hA:wordCode b (h-1) a≤T:=by
    have I:wordCode b (h-1) a<(q+1)*P:=(Nat.div_lt_iff_lt_mul hP).mp (by omega)
    omega
  have hL:=hMax a haR hA
  have hEq:v.1=a:=by
    apply le_antisymm ?_ hL
    by_contra! hContra
    have H:=ha
    rw[bad_crossing177 b h hb hh hd] at H
    have hc:crossingQ177 b h a<crossingQ177 b h (a+1):=(Finset.mem_filter.mp H).2
    rw[hQ] at hc
    have hm:=crossing_mono177 b h (a+1) v.1 hb (by omega) (hv.trans (hpow_lt177 b h hb hh))
    have hPadV:=word_pad177 b (h-1) v.1 hv
    rw[show h-1+1=h by omega] at hPadV
    have hV:crossingQ177 b h v.1≤q:=by
      unfold crossingQ177
      rw[hPadV]
      change wordCode b (h-1) v.1/P≤q
      have J:wordCode b (h-1) v.1<(q+1)*P:=by omega
      have E:wordCode b (h-1) v.1/P<q+1:=(Nat.div_lt_iff_lt_mul hP).mpr J
      omega
    omega
  have hQv:wordCode b (h-1) v.1/P=q:=by rwa[hEq]
  have hRem:wordCode b (h-1) v.1%P+v.2=P-1:=by
    have J:=Nat.mod_add_div (wordCode b (h-1) v.1) P
    rw[hQv] at J
    have hP1:P-1+1=P:=Nat.sub_add_cancel (by omega)
    nlinarith only[J,hT,hCode,hP1]
  have hMem:v.1∈badWords161 b h:=by rwa[hEq]
  obtain ⟨_,l,hl,hDigits,hGap⟩:=(bad_word_mem161 b h v.1 hb).mp hMem
  change P-1-wordCode b (h-1) v.1%P=maximalGap161 b l at hGap
  exact ⟨hEq,hRem,⟨l,hl,hDigits,by change v.2=maximalGap161 b l;omega⟩⟩

/-- Only the residual is needed to list all exceptional endpoints; the
weighted code does not need to be evaluated again. -/
private def greedyEndpoints180 (b h K:ℕ):Finset ℕ:=
  (Finset.range (h/b)).image (fun q=>b*(b^h*K-1-(greedyThreshold180 b h q).2))

theorem greedy_endpoints180 (b h K:ℕ)(hb:1 < b)(hh:0 < h)(hK:h≤K)(hd:b∣h):
    thresholdEndpoints177 b h K=greedyEndpoints180 b h K:=by
  unfold thresholdEndpoints177 greedyEndpoints180
  apply Finset.image_congr
  intro q hq
  obtain ⟨hEq,hR,_⟩:=greedy_threshold180 b h q hb hh hd (Finset.mem_range.mp hq)
  dsimp only
  rw[←hEq]
  have H:b^h*(K-1)+b^h=b^h*K:=by
    calc
      _=b^h*(K-1+1):=by ring
      _=_:=by rw[Nat.sub_add_cancel (by omega:1≤K)]
  let P:=b^h
  let A:=P*(K-1)
  let R:=wordCode b (h-1) (greedyThreshold180 b h q).1%P
  let D:=(greedyThreshold180 b h q).2
  change R+D=P-1 at hR
  change A+P=P*K at H
  have hP:0<P:=pow_pos (by omega) _
  have hP1:P-1+1=P:=Nat.sub_add_cancel (by omega)
  have E:P*K=(A+R)+D+1:=by
    calc
      P*K=A+P:=H.symm
      _=A+(P-1+1):=by rw[hP1]
      _=A+(R+D+1):=by rw[hR]
      _=_:=by ring
  have F:P*K-1-D=A+R:=by
    rw[E,Nat.add_sub_cancel,Nat.add_sub_cancel]
  exact congrArg (fun z:ℕ=>b*z) F.symm

/-- Exact multiplicities, directly from the short residual list. -/
theorem greedy_multiplicity180 (b h K r:ℕ)(hb:1 < b)(hh:0 < h)(hK:h≤K)(hd:b∣h)(hr:r<b^h):
    gridDeficit159 b h K (b*(b^h*(K-1)+r))=
      ((Finset.range (h/b)).filter (fun q=>(greedyThreshold180 b h q).2=b^h-1-r)).card:=by
  rw[threshold_multiplicity177 b h K r hb hh hK hd hr]
  congr 1
  ext q
  simp only[Finset.mem_filter]
  constructor
  · intro ⟨hq,hV⟩
    obtain ⟨hEq,hR,_⟩:=greedy_threshold180 b h q hb hh hd (Finset.mem_range.mp hq)
    rw[hEq,hV] at hR
    exact ⟨hq,by omega⟩
  · intro ⟨hq,hV⟩
    obtain ⟨hEq,hR,_⟩:=greedy_threshold180 b h q hb hh hd (Finset.mem_range.mp hq)
    rw[hEq,hV] at hR
    exact ⟨hq,by omega⟩

/-- Exact code across an arbitrary suffix of maximal digits; combines
the suffix's weighted code with the geometric carry deficit. -/
theorem maximal_suffix180 (b s t x:ℕ)(hb:1 < b)(hx:x < b^s):
    wordCode b (s+t) (b^t*x+(b^t-1))+maximalGap161 b t+1 =
      b^t*(wordCode b s x+t*x+t+1):=by
  induction t with
  |zero=>simp[maximalGap161]
  |succ t ih=>
    let P:=b^t
    let a:=P*x+(P-1)
    have hP:0 < P:=pow_pos (by omega) _
    have hA:a < b^(s+t):=by
      have E:=Nat.mul_le_mul_left P (show x+1≤b^s by omega)
      rw[pow_add,mul_comm (b^s)] 
      dsimp[a,P] at *
      nlinarith only[E,show b^t-1+1=b^t by exact Nat.sub_add_cancel (by omega)]
    have hForm:b^(t+1)*x+(b^(t+1)-1)=b*a+(b-1):=by
      rw[pow_succ']
      dsimp[a,P]
      have E:b^t-1+1=b^t:=Nat.sub_add_cancel (by omega)
      have F:b*b^t-1+1=b*b^t:=Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.mul_pos (by omega:0<b) hP))
      nlinarith only[E,F,congrArg (fun z:ℕ=>b*z) E,show b-1+1=b from Nat.sub_add_cancel (by omega)]
    have hNext:b*a+(b-1) < b^(s+t+1):=by
      rw[pow_succ']
      have E:=Nat.mul_le_mul_left b (show a+1≤b^(s+t) by omega)
      nlinarith only[E,show b-1+1=b from Nat.sub_add_cancel (by omega)]
    have hCode:=low_code159 b (s+t) (b*a+(b-1)) hb hNext
    rw[Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by omega:b-1<b),Nat.mul_add_div (by omega:0<b),Nat.div_eq_of_lt (by omega:b-1<b),add_zero] at hCode
    have hI:wordCode b (s+t) a+maximalGap161 b t+1=P*(wordCode b s x+t*x+t+1):=ih
    have hI2:=congrArg (fun z:ℕ=>b*z) hI
    have hAp:a+1=P*(x+1):=by
      dsimp[a];have E:P-1+1=P:=Nat.sub_add_cancel (by omega);nlinarith only[E]
    have hAp2:=congrArg (fun z:ℕ=>b*z) hAp
    rw[show s+(t+1)=s+t+1 by omega,hForm,hCode,maximalGap161,pow_succ']
    change b-1+b*(wordCode b (s+t) a+a)+b*(maximalGap161 b t+1)+1=(b*P)*(wordCode b s x+(t+1)*x+(t+1)+1)
    nlinarith only[hI2,hAp2,show b-1+1=b from Nat.sub_add_cancel (by omega)]

private theorem gap_step180 (b l:ℕ)(hb:0 < b):
    maximalGap161 b (l+1)=maximalGap161 b l+b^(l+1):=by
  induction l with
  |zero=>simp[maximalGap161]
  |succ l ih=>
    calc
      maximalGap161 b (l+1+1)=b*(maximalGap161 b (l+1)+1):=rfl
      _=b*(maximalGap161 b l+b^(l+1)+1):=by rw[ih]
      _=maximalGap161 b (l+1)+b^(l+1+1):=by
        rw[show maximalGap161 b (l+1)=b*(maximalGap161 b l+1) by rfl,pow_succ'];ring

private theorem suffix_multiple180 (b h a t:ℕ)(hb:1 < b)(ht:t≤h)
    (ha:a < b^h)(hR:a%b^t=b^t-1):
    b^t∣wordCode b h a+maximalGap161 b t+1:=by
  let x:=a/b^t
  have hP:0 < b^t:=pow_pos (by omega) _
  have hx:x<b^(h-t):=by
    apply (Nat.div_lt_iff_lt_mul hP).mpr
    rw[←pow_add,Nat.sub_add_cancel ht]
    exact ha
  have hForm:a=b^t*x+(b^t-1):=by
    have E:=Nat.mod_add_div a (b^t)
    rw[hR] at E
    dsimp[x];omega
  have H:=maximal_suffix180 b (h-t) t x hb hx
  rw[Nat.sub_add_cancel ht,←hForm] at H
  exact ⟨_,H⟩

/-- A boundary deficit with geometric index l cannot coexist with
l+2 maximal trailing digits. Thus the actual carry has length l or l+1,
not an arbitrary larger length. -/
theorem carry_width180 (b h a q l:ℕ)(hb:1 < b)(hh:0 < h)
    (ha:a < b^(h-1))(hl:l+2≤h-1)
    (hEq:wordCode b (h-1) a+maximalGap161 b l+1=(q+1)*b^h):
    a%b^(l+2)≠b^(l+2)-1:=by
  intro hR
  let Q:=b^(l+2)
  have hQ:0 < Q:=pow_pos (by omega) _
  have hDiv:=suffix_multiple180 b (h-1) a (l+2) hb hl ha hR
  have hP:Q∣b^h:=pow_dvd_pow b (by omega)
  have hD:Q∣wordCode b (h-1) a+maximalGap161 b l+1:=by rw[hEq];exact dvd_mul_of_dvd_right hP _
  have hGap:maximalGap161 b (l+2)=maximalGap161 b l+b^(l+1)+Q:=by
    rw[show l+2=l+1+1 by omega,gap_step180 b (l+1) (by omega),gap_step180 b l (by omega)]
  have hSum:wordCode b (h-1) a+maximalGap161 b (l+2)+1=
      (wordCode b (h-1) a+maximalGap161 b l+1)+(b^(l+1)+Q):=by rw[hGap];ring
  rw[hSum] at hDiv
  have hWrong:Q∣b^(l+1)+Q:=(Nat.dvd_add_iff_right hD).mpr hDiv
  have hWrong':Q∣b^(l+1):=(Nat.dvd_add_iff_left (dvd_refl Q)).mpr hWrong
  have hLt:b^(l+1)<Q:=Nat.pow_lt_pow_right hb (by omega)
  exact (not_le_of_gt hLt) (Nat.le_of_dvd (pow_pos (by omega) _) hWrong')

theorem greedy_carry_width180 (b h q l:ℕ)(hb:1 < b)(hh:0 < h)(hl:l+2≤h-1)
    (hGap:(greedyThreshold180 b h q).2=maximalGap161 b l):
    (greedyThreshold180 b h q).1%b^(l+2)≠b^(l+2)-1:=by
  obtain ⟨ha,hC,_⟩:=greedy_spec180 b (h-1) ((q+1)*b^h-1) hb
  change (greedyThreshold180 b h q).1<b^(h-1) at ha
  change wordCode b (h-1) (greedyThreshold180 b h q).1+(greedyThreshold180 b h q).2=(q+1)*b^h-1 at hC
  rw[hGap] at hC
  apply carry_width180 b h (greedyThreshold180 b h q).1 q l hb hh ha hl
  have H:0<(q+1)*b^h:=Nat.mul_pos (by omega) (pow_pos (by omega) _)
  omega

private theorem code_mod_base180 (b s x:ℕ)(hb:1 < b)(hx:x<b^s):
    wordCode b s x≡x [MOD b]:=by
  cases s with
  |zero=>
    have hX:x=0:=by simpa using hx
    simp[wordCode,hX,Nat.ModEq]
  |succ s=>
    rw[low_code159 b s x hb hx]
    have H:b*(wordCode b s (x/b)+x/b)≡0 [MOD b]:=Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have J:x%b≡x [MOD b]:=Nat.mod_modEq _ _
    simpa using (H.add_left (x%b)).trans J

/-- At the actual carry width (which is l or l+1), the next higher
digit is subject to an exact linear congruence. The two cases have
different residues, zero and one, for (t+1)(x+1). -/
theorem carry_congruence180 (b h a q l t:ℕ)(hb:1 < b)(hh:0 < h)
    (ha:a < b^(h-1))(ht:t≤h-1)(h1:l≤t)(h2:t≤l+1)
    (hR:a%b^t=b^t-1)
    (hEq:wordCode b (h-1) a+maximalGap161 b l+1=(q+1)*b^h):
    ((t+1)*(a/b^t+1))%b=t-l:=by
  let P:=b^t
  let x:=a/P
  let s:=h-1-t
  let F:=wordCode b s x+t*x+t+1
  have hP:0 < P:=pow_pos (by omega) _
  have hx:x<b^s:=by
    apply (Nat.div_lt_iff_lt_mul hP).mpr
    dsimp[P,s]
    rw[←pow_add,Nat.sub_add_cancel ht]
    exact ha
  have hA:a=P*x+(P-1):=by
    have H:=Nat.mod_add_div a P
    change a%P=P-1 at hR
    rw[hR] at H
    dsimp[x];omega
  have hF:=maximal_suffix180 b s t x hb hx
  have hS:s+t=h-1:=by dsimp[s];omega
  rw[hS] at hF
  change wordCode b (h-1) (P*x+(P-1))+maximalGap161 b t+1=P*F at hF
  rw[←hA] at hF
  have hGap:maximalGap161 b t=maximalGap161 b l+P*(t-l):=by
    rcases (show t=l∨t=l+1 by omega) with H|H
    · subst t;simp
    · subst t;dsimp[P];rw[gap_step180 b l (by omega)]
      simp
  rw[hGap] at hF
  have hPower:b^h=P*b^(h-t):=by
    dsimp[P];rw[←pow_add,show t+(h-t)=h by omega]
  have hPF:P*((q+1)*b^(h-t)+(t-l))=P*F:=by
    have J:wordCode b (h-1) a+maximalGap161 b l+1=(q+1)*(P*b^(h-t)):=by rwa[←hPower]
    nlinarith only[hF,J]
  have hF':F=(q+1)*b^(h-t)+(t-l):=(Nat.eq_of_mul_eq_mul_left hP hPF).symm
  have hD:b∣b^(h-t):=dvd_pow_self b (by omega)
  have hD':b∣(q+1)*b^(h-t):=dvd_mul_of_dvd_right hD _
  have hMod:F≡t-l [MOD b]:=by
    rw[hF']
    have E:=Nat.modEq_zero_iff_dvd.mpr hD'
    simpa using E.add_right (t-l)
  have hCode:=code_mod_base180 b s x hb hx
  have hFM:F≡(t+1)*(x+1) [MOD b]:=by
    have E:=hCode.add_right (t*x+t+1)
    convert E using 1 <;> (try dsimp[F]) <;> ring
  have hResult:=hFM.symm.trans hMod
  change ((t+1)*(x+1))%b=(t-l)%b at hResult
  rw[Nat.mod_eq_of_lt (by omega:t-l<b)] at hResult
  exact hResult

theorem greedy_carry_congruence180 (b h q l t:ℕ)(hb:1 < b)(hh:0 < h)
    (ht:t≤h-1)(h1:l≤t)(h2:t≤l+1)
    (hR:(greedyThreshold180 b h q).1%b^t=b^t-1)
    (hGap:(greedyThreshold180 b h q).2=maximalGap161 b l):
    ((t+1)*((greedyThreshold180 b h q).1/b^t+1))%b=t-l:=by
  obtain ⟨ha,hC,_⟩:=greedy_spec180 b (h-1) ((q+1)*b^h-1) hb
  change (greedyThreshold180 b h q).1<b^(h-1) at ha
  change wordCode b (h-1) (greedyThreshold180 b h q).1+(greedyThreshold180 b h q).2=(q+1)*b^h-1 at hC
  rw[hGap] at hC
  apply carry_congruence180 b h (greedyThreshold180 b h q).1 q l t hb hh ha ht h1 h2 hR
  have H:0<(q+1)*b^h:=Nat.mul_pos (by omega) (pow_pos (by omega) _)
  omega


private def rep183 (b:ℕ):ℕ→ℕ
  | 0 =>0
  | n + 1 =>b*rep183 b n+1

theorem rep_pos183 (b n:ℕ)(hn:0<n):0<rep183 b n:=by
  cases n with
  |zero=>omega
  |succ n=>simp[rep183]

theorem rep_mono183 (b a c:ℕ)(hb:1<b)(hac:a≤c):rep183 b a≤rep183 b c:=by
  apply Nat.le_induction (m:=a) (n:=c) (P:=fun t _=>rep183 b a≤rep183 b t) (le_refl _) ?_ hac
  intro t _ ih
  rw[rep183]
  have E:=Nat.le_mul_of_pos_left (rep183 b t) (show 0<b by omega)
  omega

theorem rep_add183 (b h k:ℕ):rep183 b (h+k)=rep183 b h+b^h*rep183 b k:=by
  induction h with
  |zero=>simp[rep183]
  |succ h ih=>
    rw[show h+1+k=(h+k)+1 by omega,rep183,ih,rep183,pow_succ]
    ring

theorem rep_lt183 (b h:ℕ)(hb:1<b):rep183 b h<b^h:=by
  induction h with
  |zero=>simp[rep183]
  |succ h ih=>
    rw[rep183,pow_succ]
    have H:=Nat.mul_le_mul_left b (show rep183 b h+1≤b^h by omega)
    nlinarith only[H,hb]

theorem rep_binary183 (h:ℕ):rep183 2 h+1=2^h:=by
  induction h with
  |zero=>simp[rep183]
  |succ h ih=>rw[rep183,pow_succ];omega

theorem reflected_steps183 (b N l j:ℕ)(hb:1<b)
    (hBound:b*rep183 b (l+j+1)<N):
    rumorSeq b N (N-b*rep183 b (l+1)) j=N+j-b*rep183 b (l+j+1):=by
  induction j with
  |zero=>simp[rumorSeq]
  |succ j ih=>
    have hMon:=rep_mono183 b (l+j+1) (l+(j+1)+1) hb (by omega)
    have hMul:=Nat.mul_le_mul_left b hMon
    have hOld:b*rep183 b (l+j+1)<N:=by omega
    rw[rumorSeq,ih hOld]
    let d:=b*rep183 b (l+j+1)
    let e:=b*rep183 b (l+(j+1)+1)
    let M:=N+j+1
    have he:e=b*(d+1):=by
      dsimp[e,d]
      rw[show l+(j+1)+1=(l+j+1)+1 by omega,rep183]
    have hd:d≤N+j:=by dsimp[d];omega
    have heN:e<M:=by dsimp[e,M];omega
    have heP:0<e:=by dsimp[e];exact Nat.mul_pos (by omega) (rep_pos183 _ _ (by omega))
    have hZ:N+j-b*rep183 b (l+j+1)+d=N+j:=by
      change N+j-d+d=N+j;omega
    have hR:M-e+e=M:=by omega
    have hBM:b-1+1=b:=by omega
    have hEq:b*(N+j-b*rep183 b (l+j+1))=(b-1)*M+(M-e):=by
      dsimp[M] at heN hR ⊢
      nlinarith only [he,hZ,hR,hBM,congrArg (fun x:ℕ=>b*x) hZ,congrArg (fun x:ℕ=>x*(N+j+1)) hBM]
    rw[hEq,show j+1+N=M by dsimp[M];omega,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega:M-e<M)]
    dsimp[M,e];omega

theorem repunit_return183 (b h k l:ℕ)(hb:1<b)(hh:0<h)(hk:0<k)(hl:l≤h-1):
    let K:=rep183 b k+1
    let N:=b^(h+1)*K
    let T:=h+k-l-1
    rumorSeq b N (N-b*rep183 b (l+1)) T
      =T+b*(b^h-rep183 b h):=by
  dsimp only
  let K:=rep183 b k+1
  let N:=b^(h+1)*K
  let T:=h+k-l-1
  have hIdx:l+T+1=h+k:=by dsimp[T];omega
  have hRep:=rep_add183 b h k
  have hLt:=rep_lt183 b h hb
  have hMul:=Nat.mul_lt_mul_of_pos_left hLt (show 0<b by omega)
  have hTot:b*rep183 b (l+T+1)<N:=by
    rw[hIdx,hRep]
    dsimp[N,K];rw[pow_succ]
    nlinarith only[hMul]
  have HR:=reflected_steps183 b N l T hb hTot
  rw[HR,hIdx,hRep]
  have hSub:b^h-rep183 b h+rep183 b h=b^h:=by omega
  have hSubMul:=congrArg (fun x:ℕ=>b*x) hSub
  have hEqu:b*rep183 b (l+T+1)+b*(b^h-rep183 b h)=N:=by
    rw[hIdx,hRep]
    dsimp[N,K];rw[pow_succ];nlinarith only[hSubMul]
  rw[hIdx,hRep] at hEqu
  omega


theorem carry_index183 (b h a l:ℕ)(hb:1 < b)(hh:0 < h)(hd:b∣h)(hl:l≤h-1)
    (hDigits:a%b^l=b^l-1)
    (hC:∀ t≤h-1,l≤t→t≤l+1→a%b^t=b^t-1→((t+1)*(a/b^t+1))%b=t-l):
    ¬ b∣l+2:=by
  intro hBad
  have hStep:l+1≤h-1:=by
    by_contra! hContra
    have E:l+2=h+1:=by omega
    rw[E] at hBad
    have K:=Nat.dvd_sub hBad hd
    rw[show h+1-h=1 by omega] at K
    have :=Nat.le_of_dvd (by decide:0<1) K
    omega
  have h0:=hC l hl le_rfl (by omega) hDigits
  have hDiv:b∣(l+1)*(a/b^l+1):=Nat.dvd_iff_mod_eq_zero.mpr (by simpa using h0)
  have H:b∣(l+2)*(a/b^l+1):=dvd_mul_of_dvd_left hBad _
  have hSub:(l+2)*(a/b^l+1)-(l+1)*(a/b^l+1)=a/b^l+1:=by
    rw[show l+2=l+1+1 by omega,add_mul,one_mul,Nat.add_sub_cancel_left]
  have hx:b∣a/b^l+1:=by
    have I:=Nat.dvd_sub H hDiv
    rwa[hSub] at I
  have hp:0<b^l:=pow_pos (by omega) _
  have Eq:a+1=b^l*(a/b^l+1):=by
    have E:=Nat.mod_add_div a (b^l)
    rw[hDigits] at E
    rw[mul_add, mul_one]
    omega
  have hPower:b^(l+1)∣a+1:=by
    obtain ⟨z,hz⟩:=hx
    rw[Eq,hz,pow_succ]
    exact ⟨z,by ring⟩
  have hR:a%b^(l+1)=b^(l+1)-1:=by
    let P:=b^(l+1)
    have hP:1<P:=by
      dsimp[P]
      exact Nat.one_lt_pow (by omega) hb
    have hm:(a+1)%P=0:=Nat.dvd_iff_mod_eq_zero.mp hPower
    rw[Nat.add_mod,Nat.mod_eq_of_lt hP] at hm
    have J:P∣a%P+1:=Nat.dvd_iff_mod_eq_zero.mpr hm
    have H:=Nat.le_of_dvd (by omega:0<a%P+1) J
    have L:=Nat.mod_lt a (by omega:0<P)
    change a%P=P-1
    omega
  have H2:=hC (l+1) hStep (by omega) le_rfl hR
  have hD2:b∣(l+2)*(a/b^(l+1)+1):=dvd_mul_of_dvd_left hBad _
  have M:=Nat.dvd_iff_mod_eq_zero.mp hD2
  rw[show l+1+1=l+2 by omega,M] at H2
  omega


/-- The gap left by greedy inversion is a shifted repunit. -/
theorem rep_gap183 (b l:ℕ):rep183 b (l+1)=maximalGap161 b l+1:=by
  induction l with
  |zero=>simp[rep183,maximalGap161]
  |succ l ih=>
    rw[rep183,ih,maximalGap161]

/-- At the repunit-aligned checkpoint, every boundary endpoint reaches
an exactly known short diagonal interval of late-layer starts. The
offset is independent of the particular crossing word. -/
theorem boundary_return183 (b h k l:ℕ)(hb:1 < b)(hh:0 < h)(hk:0 < k)(hl:l≤h-1):
    let K:=rep183 b k+1
    let N:=b^(h+1)*K
    let T:=h+k-l-1
    rumorSeq b N (b*(b^h*K-1-maximalGap161 b l)) T
      =T+b*(b^h-rep183 b h):=by
  dsimp only
  let K:=rep183 b k+1
  let N:=b^(h+1)*K
  let T:=h+k-l-1
  have E:N=b*(b^h*K):=by dsimp[N];rw[pow_succ];ring
  have F:b*(b^h*K-1-maximalGap161 b l)=N-b*rep183 b (l+1):=by
    rw[E,←Nat.mul_sub_left_distrib,rep_gap183]
    congr 1
    omega
  change rumorSeq b N (b*(b^h*K-1-maximalGap161 b l)) T=_
  rw[F]
  exact repunit_return183 b h k l hb hh hk hl

/-- In binary, the entire late-layer interval is logarithmic on a
power-of-two checkpoint: the offset is exactly two. -/
theorem binary_boundary183 (h k l:ℕ)(hh:0 < h)(hk:0 < k)(hl:l≤h-1):
    let T:=h+k-l-1
    rumorSeq 2 (2^(h+1+k)) (2*(2^(h+k)-1-maximalGap161 2 l)) T=T+2:=by
  have E:=boundary_return183 2 h k l (by decide) hh hk hl
  dsimp only at E ⊢
  rw[rep_binary183 k,←pow_add,←pow_add] at E
  have H:=rep_binary183 h
  have J:2*(2^h-rep183 2 h)=2:=by omega
  rw[J] at E
  exact E

end PrimeImage155

namespace Rumor186
open Finset

private theorem cycle_bounds (p : ℕ) (b : ℤ) (a q : ℕ → ℤ)
    (hp : 0 < p) (hb : 2 ≤ b)
    (hper : ∀ i, a (i+p) = a i)
    (hq : ∀ i, 0 ≤ q i ∧ q i < b)
    (hr : ∀ i, a (i+1) = b*a i - (p:ℤ)*q i) :
    ∀ i, 0 ≤ a i ∧ a i ≤ p := by
  intro i
  constructor
  · by_contra! h
    have H (k : ℕ) : a (i+k) ≤ a i - (k:ℤ) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show i+(k+1)=i+k+1 by omega,hr]
        have hQ := (hq (i+k)).1
        have hP : (0:ℤ)<p := by exact_mod_cast hp
        have hh : a (i+k) ≤ -1 := by omega
        have E : b*a (i+k) ≤ 2*a (i+k) := mul_le_mul_of_nonpos_right hb (by omega)
        have F : 0 ≤ (p:ℤ)*q (i+k) := mul_nonneg (by omega) hQ
        push_cast
        omega
    have E := H p
    rw [hper] at E
    omega
  · by_contra! h
    have H (k : ℕ) : a i + (k:ℤ) ≤ a (i+k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show i+(k+1)=i+k+1 by omega,hr]
        have hQ := (hq (i+k)).2
        have hP : (0:ℤ)<p := by exact_mod_cast hp
        have hh : 1 ≤ a (i+k)-(p:ℤ) := by omega
        have E : 2*(a (i+k)-(p:ℤ)) ≤ b*(a (i+k)-(p:ℤ)) :=
          mul_le_mul_of_nonneg_right hb (by omega)
        have F : (p:ℤ)*q (i+k) ≤ (p:ℤ)*(b-1) :=
          mul_le_mul_of_nonneg_left (by omega) (by omega)
        push_cast
        nlinarith only [ih,E,F,hh]
    have E := H p
    rw [hper] at E
    omega

private theorem cycle_interior (p : ℕ) (b : ℤ) (a q : ℕ → ℤ)
    (hp : 1 < p) (hb : 2 ≤ b)
    (hper : ∀ i, a (i+p) = a i)
    (hq : ∀ i, 0 ≤ q i ∧ q i < b)
    (hr : ∀ i, a (i+1) = b*a i - (p:ℤ)*q i)
    (hprim : ∀ i j : ℕ, i < p → j < p → i ≠ j → ∃ k, q (i+k) ≠ q (j+k)) :
    ∀ i, 0 < a i ∧ a i < p := by
  have B := cycle_bounds p b a q (by omega) hb hper hq hr
  intro i
  have hP : (0:ℤ)<p := by omega
  constructor
  · by_contra! h
    have h0 : a i=0 := by have E := (B i).1; omega
    have H (k : ℕ) : a (i+k)=0 := by
      induction k with
      | zero => simpa
      | succ k ih =>
        rw [show i+(k+1)=i+k+1 by omega,hr,ih,mul_zero]
        have E := (B (i+k+1)).1
        rw [hr,ih,mul_zero] at E
        have F : 0 ≤ (p:ℤ)*q (i+k) := mul_nonneg (by omega) (hq _).1
        omega
    have Q (k : ℕ) : q (i+k)=0 := by
      have E := H (k+1)
      rw [show i+(k+1)=i+k+1 by omega,hr,H k,mul_zero] at E
      have F := (hq (i+k)).1
      by_contra hn
      have G : 0 < (p:ℤ)*q (i+k) := mul_pos hP (by omega)
      omega
    -- A cyclic shift of the constant tail forces the entire period constant.
    have P (j r : ℕ) : a (j+r*p) = a j := by
      induction r with
      | zero => simp
      | succ t ih => rw [Nat.succ_mul,←add_assoc,hper,ih]
    have Z (j : ℕ) : a j=0 := by
      rw [←P j i]
      have E : i ≤ j+i*p := by
        have F := Nat.mul_le_mul_left i (show 1 ≤ p by omega)
        omega
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le E
      rw [hk,H]
    have Zq (j : ℕ) : q j=0 := by
      have E := hr j
      rw [Z (j+1),Z j,mul_zero] at E
      have F := (hq j).1
      by_contra hn
      have G : 0 < (p:ℤ)*q j := mul_pos hP (by omega)
      omega
    obtain ⟨k,hk⟩:=hprim 0 1 (by omega) hp (by decide)
    exact hk (by rw [Zq,Zq])
  · by_contra! h
    have h0 : a i=(p:ℤ) := by have E := (B i).2; omega
    have H (k : ℕ) : a (i+k)=(p:ℤ) := by
      induction k with
      | zero => simpa
      | succ k ih =>
        rw [show i+(k+1)=i+k+1 by omega,hr,ih]
        have E := (B (i+k+1)).2
        rw [hr,ih] at E
        have F : (p:ℤ)*q (i+k) ≤ (p:ℤ)*(b-1) :=
          mul_le_mul_of_nonneg_left (by have := (hq (i+k)).2;omega) (by omega)
        nlinarith only [E,F]
    have P (j r : ℕ) : a (j+r*p) = a j := by
      induction r with
      | zero => simp
      | succ t ih => rw [Nat.succ_mul,←add_assoc,hper,ih]
    have Z (j : ℕ) : a j=(p:ℤ) := by
      rw [←P j i]
      have E : i ≤ j+i*p := by
        have F := Nat.mul_le_mul_left i (show 1 ≤ p by omega)
        omega
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le E
      rw [hk,H]
    have Zq (j : ℕ) : q j=b-1 := by
      have E := hr j
      rw [Z (j+1),Z j] at E
      have F := (hq j).2
      by_contra hn
      have G : (p:ℤ)*q j < (p:ℤ)*(b-1) :=
        mul_lt_mul_of_pos_left (by omega) hP
      nlinarith only [E,G]
    obtain ⟨k,hk⟩:=hprim 0 1 (by omega) hp (by decide)
    exact hk (by rw [Zq,Zq])

private theorem no_primitive_cycle (p : ℕ) (b : ℤ) (a q : ℕ → ℤ)
    (hp : 1 < p) (hb : 2 ≤ b)
    (hper : ∀ i, a (i+p) = a i)
    (hq : ∀ i, 0 ≤ q i ∧ q i < b)
    (hr : ∀ i, a (i+1) = b*a i - (p:ℤ)*q i)
    (hprim : ∀ i j : ℕ, i < p → j < p → i ≠ j → ∃ k, q (i+k) ≠ q (j+k)) :
    False := by
  classical
  have B := cycle_interior p b a q hp hb hper hq hr hprim
  let f := fun i=> (a i).toNat
  have hc : (Finset.Ico 1 p).card < (Finset.range p).card := by
    simp [Nat.card_Ico]
    omega
  have hf : ∀ i ∈ Finset.range p, f i ∈ Finset.Ico 1 p := by
    intro i hi
    have E := B i
    simp only [Finset.mem_Ico,f]
    omega
  obtain ⟨i,hi,j,hj,hij,hfij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hf
  have hA : a i=a j := by
    have E:=B i
    have F:=B j
    dsimp [f] at hfij
    omega
  have S (i j : ℕ) (h : a i=a j) : a (i+1)=a (j+1) ∧ q i=q j := by
    have E:=hr i
    have F:=hr j
    rw [h] at E
    have bi:=B (i+1)
    have bj:=B (j+1)
    have hP : (0:ℤ)<p := by omega
    have Q : q i=q j := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · have G : (p:ℤ)*(q i+1) ≤ (p:ℤ)*q j :=
          mul_le_mul_of_nonneg_left (by omega) (by omega)
        nlinarith only [E,F,G,bi.2,bj.1]
      · have G : (p:ℤ)*(q j+1) ≤ (p:ℤ)*q i :=
          mul_le_mul_of_nonneg_left (by omega) (by omega)
        nlinarith only [E,F,G,bi.1,bj.2]
    rw [Q] at E
    exact ⟨E.trans F.symm,Q⟩
  have H (k : ℕ) : a (i+k)=a (j+k) := by
    induction k with
    | zero => simpa
    | succ k ih => simpa only [Nat.add_succ] using (S _ _ ih).1
  obtain ⟨k,hk⟩ := hprim i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
  exact hk (S _ _ (H k)).2

/-- A finite primitive lag cannot persist across a sufficiently long
triple overlap. This is a general-base integer certificate. -/
theorem finite_overlap (p m : ℕ) (b M Q L S W : ℤ) (x q : ℕ → ℤ)
    (hp : 0 < p) (hb : 2 ≤ b) (_hM : 0 < M) (hQpos : 0 < Q)
    (hx : ∀ i ≤ m+2*p, 0 < x i ∧ x i < M+i)
    (hq : ∀ i < m+2*p, 0 ≤ q i ∧ q i < b)
    (hr : ∀ i < m+2*p, x (i+1)=b*x i-(M+(i:ℤ)+1)*q i)
    (hPair : ∀ i < m+p, q (i+p)=q i)
    (hStrip : ∀ i ≤ m+2*p, L ≤ Q*x i-S*(i:ℤ) ∧ Q*x i-S*(i:ℤ) ≤ L+W)
    (hprim : ∀ i j : ℕ, i < p → j < p → i ≠ j →
      ∃ k, q ((i+k)%p) ≠ q ((j+k)%p))
    (hpow : 2*W < Q*b^m) : False := by
  let D := fun i=>x (i+2*p)-2*x (i+p)+x i
  have hD (i : ℕ) (hi : i < m) : D (i+1)=b*D i := by
    have A:=hr i (by omega)
    have B:=hr (i+p) (by omega)
    have C:=hr (i+2*p) (by omega)
    have HQ:=hPair i (by omega)
    have HQ2:=hPair (i+p) (by omega)
    rw [show i+p+p=i+2*p by omega,HQ] at HQ2
    rw [HQ] at B
    rw [HQ2] at C
    dsimp [D]
    rw [show i+1+2*p=i+2*p+1 by omega,show i+1+p=i+p+1 by omega,A,B,C]
    push_cast
    ring
  have hExp (i : ℕ) (hi : i ≤ m) : D i=b^i*D 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [hD i (by omega),ih (by omega),pow_succ];ring
  have hB : -2*W ≤ Q*D m ∧ Q*D m ≤ 2*W := by
    have A:=hStrip m (by omega)
    have B:=hStrip (m+p) (by omega)
    have C:=hStrip (m+2*p) (by omega)
    dsimp[D]
    push_cast at B C
    constructor <;> nlinarith only[A.1,A.2,B.1,B.2,C.1,C.2]
  have hZero : D 0=0 := by
    by_contra hn
    have E0:=congrArg (fun v:ℤ=>Q*v) (hExp m le_rfl)
    have E:Q*D m=(Q*b^m)*D 0:=by simpa only[mul_assoc] using E0
    have hPos : 0 < Q*b^m := mul_pos hQpos (pow_pos (by omega) _)
    rcases lt_or_gt_of_ne hn with h | h
    · have hL : (Q*b^m)*D 0 ≤ (Q*b^m)*(-1) := mul_le_mul_of_nonneg_left (by omega) hPos.le
      linarith only [hL,E,hpow,hB.1]
    · have hL : (Q*b^m)*1 ≤ (Q*b^m)*D 0 := mul_le_mul_of_nonneg_left (by omega) hPos.le
      linarith only [hL,E,hpow,hB.2]
  have hZ (i : ℕ) (hi : i ≤ m) : D i=0 := by rw [hExp i hi,hZero,mul_zero]
  let d := fun i=>x (i+p)-x i
  have hCycle : d p=d 0 := by
    have E:=hZ 0 (by omega)
    dsimp [D] at E
    dsimp [d]
    rw [show p+p=0+2*p by omega]
    simp only [zero_add] at E ⊢
    omega
  have hStep (i : ℕ) (hi : i < p) :
      d (i+1)=b*d i-(p:ℤ)*q i := by
    have A:=hr i (by omega)
    have B:=hr (i+p) (by omega)
    rw [hPair i (by omega)] at B
    dsimp [d]
    rw [show i+1+p=i+p+1 by omega,A,B]
    push_cast
    ring
  let a := fun i=>d (i%p)
  let r := fun i=>q (i%p)
  have hp0 : 0 < p := hp
  have hper (i : ℕ) : a (i+p)=a i := by
    dsimp[a];rw[Nat.add_mod_right]
  have hQ (i : ℕ) : 0 ≤ r i ∧ r i < b := hq (i%p) (by have := Nat.mod_lt i hp0;omega)
  have hR (i : ℕ) : a (i+1)=b*a i-(p:ℤ)*r i := by
    dsimp[a,r]
    have hI:=Nat.mod_lt i hp0
    rw [←Nat.mod_add_mod i p 1]
    by_cases H:i%p+1=p
    · rw [H,Nat.mod_self]
      have E := hStep _ hI
      rw [H,hCycle] at E
      exact E
    · rw [Nat.mod_eq_of_lt (by omega:i%p+1 < p)]
      exact hStep _ hI
  have hP (i j : ℕ) (hi : i < p) (hj : j < p) (hne : i≠j) :
      ∃ k, r (i+k)≠r (j+k) := hprim i j hi hj hne
  by_cases P : 1 < p
  · exact no_primitive_cycle p b a r P hb hper hQ hR hP
  · have hp1:p=1:=by omega
    subst p
    have E := cycle_bounds 1 b a r (by decide) hb hper hQ hR 0
    have hA : a 0=d 0 := by simp[a]
    rw[hA] at E
    have hD0 : d 0=x 1-x 0 := by simp[d]
    have hStep0:=hStep 0 (by decide)
    have hCycle0:=hCycle
    rw [zero_add] at hStep0
    have U:=hx 0 (by omega)
    have V:=hr 0 (by omega)
    simp only [zero_add,Nat.cast_zero,add_zero] at V U
    have W:=hq 0 (by omega)
    have hd: d 0=0 ∨ d 0=1 := by omega
    rcases hd with hd0 | hd1
    · rw [hCycle0,hd0] at hStep0
      have hq0:q 0=0 := by simp at hStep0;omega
      rw [hq0,mul_zero,sub_zero] at V
      have hL : 2*x 0 ≤ b*x 0 := mul_le_mul_of_nonneg_right hb (by omega)
      omega
    · rw [hCycle0,hd1] at hStep0
      have hq0:q 0=b-1 := by simp at hStep0;omega
      rw [hq0] at V
      have H : x 0 ≤ M-1 := by omega
      have E : 0 ≤ (b-1)*(M+1-x 0) := mul_nonneg (by omega) (by omega)
      have F : 0 < (b-1)*(M+1-x 0) := mul_pos (by omega) (by omega)
      nlinarith only [V,hd1,hD0,F]

/-- The primitive condition is unnecessary. A nonprimitive observed
word can be reduced to a shorter lag without losing any observations. -/
theorem arbitrary_overlap (p m : ℕ) (b M Q L S W : ℤ) (x q : ℕ → ℤ)
    (hp : 0 < p) (hb : 2 ≤ b) (hM : 0 < M) (hQpos : 0 < Q)
    (hx : ∀ i ≤ m+2*p, 0 < x i ∧ x i < M+i)
    (hq : ∀ i < m+2*p, 0 ≤ q i ∧ q i < b)
    (hr : ∀ i < m+2*p, x (i+1)=b*x i-(M+(i:ℤ)+1)*q i)
    (hPair : ∀ i < m+p, q (i+p)=q i)
    (hStrip : ∀ i ≤ m+2*p, L ≤ Q*x i-S*(i:ℤ) ∧ Q*x i-S*(i:ℤ) ≤ L+W)
    (hpow : 2*W < Q*b^m) : False := by
  induction p using Nat.strong_induction_on generalizing m with
  | h p ih =>
    by_cases hprim : ∀ i j : ℕ, i < p → j < p → i ≠ j →
      ∃ k, q ((i+k)%p) ≠ q ((j+k)%p)
    · exact finite_overlap p m b M Q L S W x q hp hb hM hQpos hx hq hr hPair hStrip hprim hpow
    · push Not at hprim
      obtain ⟨i,j,hi,hj,hij,h⟩:=hprim
      wlog hlt:i < j generalizing i j
      · exact this j i hj hi (Ne.symm hij) (fun k=>(h k).symm) (by omega)
      let d:=j-i
      let m':=m+2*p-2*d
      have hd:0 < d:=by dsimp[d];omega
      have hdp:d < p:=by dsimp[d];omega
      have hE:d+i=j:=by dsimp[d];omega
      have hcyc (n : ℕ) : q (n%p)=q ((n+d)%p) := by
        have E:=h (p-i+n)
        have A:i+(p-i+n)=n+p:=by omega
        have B:j+(p-i+n)=n+d+p:=by omega
        rw[A,B,Nat.add_mod_right,Nat.add_mod_right] at E
        exact E
      have hword (n : ℕ) (hn:n < m+2*p) : q n=q (n%p) := by
        induction n using Nat.strong_induction_on with
        | h n ind =>
          by_cases H:n < p
          · rw[Nat.mod_eq_of_lt H]
          · have E:=hPair (n-p) (by omega)
            have F:n-p+p=n:=by omega
            rw[F] at E
            rw[E,ind (n-p) (by omega) (by omega)]
            have Qeq: n=(n-p)+p:=by omega
            conv_rhs => rw[Qeq,Nat.add_mod_right]
      have hTot:m'+2*d=m+2*p:=by dsimp[m'];omega
      have hM':m ≤ m':=by dsimp[m'];omega
      have hpow' : 2*W < Q*b^m' := by
        have F:b^m ≤ b^m':=pow_le_pow_right₀ (by omega) hM'
        exact hpow.trans_le (mul_le_mul_of_nonneg_left F hQpos.le)
      apply ih d hdp m' hd (by rw[hTot];exact hx)
        (by rw[hTot];exact hq) (by rw[hTot];exact hr) ?_
        (by rw[hTot];exact hStrip) hpow'
      intro n hn
      have A:n < m+2*p:=by omega
      have B:n+d < m+2*p:=by omega
      have E:=hcyc n
      rw[hword (n+d) B,hword n A]
      exact E.symm
end Rumor186

namespace Rumor186
open OMA.S_oeis_a177356 (rumorSeq)

private def quotient (b n z : ℕ) (i : ℕ) : ℕ :=
  (b*rumorSeq b n z i)/(n+i+1)

/-- Any sufficiently long lag overlap of quotient digits forces a zero,
in every integer base, without a primitive-period requirement. -/
theorem strip_lag_zero (b n z a p m : ℕ) (Q L S W : ℤ)
    (hb : 1 < b) (hn : 0 < n) (ha : 0 < a) (hp : 0 < p)
    (hQpos : 0 < Q)
    (hStrip : ∀ i ≤ m+2*p,
      L ≤ Q*(rumorSeq b n z (a+i):ℤ)-S*(i:ℤ) ∧
      Q*(rumorSeq b n z (a+i):ℤ)-S*(i:ℤ) ≤ L+W)
    (hpow : 2*W < Q*(b:ℤ)^m)
    (hLag : ∀ i < m+p, quotient b n z (a+i+p)=quotient b n z (a+i)) :
    ∃ k, rumorSeq b n z k=0 := by
  by_contra! h
  let M := n+a
  let x := fun i=>rumorSeq b n z (a+i)
  let q := fun i=>quotient b n z (a+i)
  have hX (i : ℕ) : 0 < x i ∧ x i < M+i := by
    constructor
    · exact Nat.pos_of_ne_zero (h (a+i))
    · dsimp[x,M]
      obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero (show a+i≠0 by omega)
      rw[hj,rumorSeq]
      apply (Nat.mod_lt _ (by omega:0 < j+1+n)).trans_le
      omega
  have hQ (i : ℕ) : q i < b := by
    dsimp[q,quotient]
    apply (Nat.div_lt_iff_lt_mul (by omega:0 < n+(a+i)+1)).mpr
    have H:rumorSeq b n z (a+i)<n+(a+i)+1:=by
      have E:rumorSeq b n z (a+i)<n+a+i:=(hX i).2
      omega
    simpa only [mul_comm b] using Nat.mul_lt_mul_of_pos_left H (by omega:0 < b)
  have hR (i : ℕ) : x (i+1)+(M+i+1)*q i=b*x i := by
    dsimp[x,q,M,quotient]
    rw[show a+(i+1)=a+i+1 by omega,rumorSeq]
    rw[show a+i+1+n=n+(a+i)+1 by omega,show n+a+i+1=n+(a+i)+1 by omega]
    exact Nat.mod_add_div _ _
  apply arbitrary_overlap p m (b:ℤ) (M:ℤ) Q L S W (fun i=>(x i:ℤ)) (fun i=>(q i:ℤ))
      hp (by omega) (by dsimp[M];omega) hQpos
  · intro i _
    have E:=hX i
    exact ⟨by exact_mod_cast E.1,by exact_mod_cast E.2⟩
  · intro i _
    exact ⟨by omega,by exact_mod_cast hQ i⟩
  · intro i _
    have E:=hR i
    have F:(x (i+1):ℤ)+((M:ℤ)+i+1)*(q i:ℤ)=(b:ℤ)*(x i:ℤ):=by exact_mod_cast E
    linarith only[F]
  · intro i hi
    have A:q (i+p)=q i:=by dsimp[q];rw[show a+(i+p)=a+i+p by omega];exact hLag i hi
    exact_mod_cast A
  · intro i hi
    exact hStrip i hi
  · exact hpow

/-- Uniform width bound, now for every lag p>0, even p>m. -/
theorem long_lag_zero (b n z a p m : ℕ) (hb : 1 < b) (hn : 0 < n)
    (ha : 0 < a) (hp : 0 < p)
    (hpow : 2*(n+a+m+2*p) < b^m)
    (hLag : ∀ i < m+p, quotient b n z (a+i+p)=quotient b n z (a+i)) :
    ∃ k, rumorSeq b n z k=0 := by
  apply strip_lag_zero b n z a p m 1 0 0 ((n:ℤ)+a+m+2*p)
    hb hn ha hp (by decide)
  · intro i hi
    have hB:rumorSeq b n z (a+i)<n+a+i:=by
      obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero (show a+i≠0 by omega)
      rw[hj,rumorSeq]
      apply (Nat.mod_lt _ (by omega:0 < j+1+n)).trans_le
      omega
    simp only[one_mul,zero_mul,sub_zero,zero_add]
    constructor
    · exact_mod_cast Nat.zero_le (rumorSeq b n z (a+i))
    · have H:rumorSeq b n z (a+i) ≤ n+a+m+2*p:=by omega
      exact_mod_cast H
  · simpa only[one_mul] using (show 2*((n:ℤ)+a+m+2*p)<(b:ℤ)^m by exact_mod_cast hpow)
  · exact hLag

end Rumor186


namespace Rumor186
open OMA.S_oeis_a177356 (rumorSeq)


/-- The uniform-width periodicity exclusion has a genuinely local
consequence: the zero occurs in the observed block, not just at an
unspecified future time. -/
theorem local_long_lag_zero222 (b n z a p m : ℕ) (hb : 1 < b) (hn : 0 < n)
    (ha : 0 < a) (hp : 0 < p)
    (hpow : 2*(n+a+m+2*p) < b^m)
    (hLag : ∀ i < m+p, quotient b n z (a+i+p)=quotient b n z (a+i)) :
    ∃ i ≤ m+2*p, rumorSeq b n z (a+i)=0 := by
  by_contra! h
  let M := n+a
  let x := fun i=>rumorSeq b n z (a+i)
  let q := fun i=>quotient b n z (a+i)
  have hX (i : ℕ) : x i < M+i := by
    dsimp[x,M]
    obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero (show a+i≠0 by omega)
    rw[hj,rumorSeq]
    apply (Nat.mod_lt _ (by omega:0 < j+1+n)).trans_le
    omega
  have hQ (i : ℕ) : q i < b := by
    dsimp[q,quotient]
    apply (Nat.div_lt_iff_lt_mul (by omega:0 < n+(a+i)+1)).mpr
    have H:rumorSeq b n z (a+i)<n+(a+i)+1:=by
      have E:rumorSeq b n z (a+i)<n+a+i:=hX i
      omega
    simpa only [mul_comm b] using Nat.mul_lt_mul_of_pos_left H (by omega:0 < b)
  have hR (i : ℕ) : x (i+1)+(M+i+1)*q i=b*x i := by
    dsimp[x,q,M,quotient]
    rw[show a+(i+1)=a+i+1 by omega,rumorSeq]
    rw[show a+i+1+n=n+(a+i)+1 by omega,show n+a+i+1=n+(a+i)+1 by omega]
    exact Nat.mod_add_div _ _
  apply arbitrary_overlap p m (b:ℤ) (M:ℤ) 1 0 0 ((M:ℤ)+m+2*p)
    (fun i=>(x i:ℤ)) (fun i=>(q i:ℤ)) hp (by omega) (by dsimp[M];omega) (by decide)
  · intro i hi
    have E:=Nat.pos_of_ne_zero (h i hi)
    exact ⟨by exact_mod_cast E,by exact_mod_cast hX i⟩
  · intro i _
    exact ⟨by omega,by exact_mod_cast hQ i⟩
  · intro i _
    have E:=hR i
    have F:(x (i+1):ℤ)+((M:ℤ)+i+1)*(q i:ℤ)=(b:ℤ)*(x i:ℤ):=by exact_mod_cast E
    linarith only[F]
  · intro i hi
    have A:q (i+p)=q i:=by dsimp[q];rw[show a+(i+p)=a+i+p by omega];exact hLag i hi
    exact_mod_cast A
  · intro i hi
    have H:x i ≤ M+m+2*p:=by have J:=hX i;omega
    simp only [one_mul,zero_mul,sub_zero,zero_add]
    exact ⟨by positivity,by exact_mod_cast H⟩
  · simp only [one_mul]
    change 2*((n:ℤ)+a+m+2*p)<(b:ℤ)^m
    exact_mod_cast hpow


/-- Normalized state at the actual modulus. -/
private def norm222 (b n z i : ℕ) : ℚ := (rumorSeq b n z i : ℚ)/(n+i : ℕ)

private theorem norm_bound222 (b n z i : ℕ) (hn : 0 < n) (hi : 0 < i) :
    0 ≤ norm222 b n z i ∧ norm222 b n z i < 1 := by
  have hD : 0 < (n+i : ℕ) := by omega
  have hX : rumorSeq b n z i < n+i := by
    obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [hj,rumorSeq]
    have H := Nat.mod_lt (b*rumorSeq b n z j) (show 0 < j+1+n by omega)
    omega
  unfold norm222
  have hd : 0 < ((n+i : ℕ):ℚ) := by exact_mod_cast hD
  exact ⟨div_nonneg (by positivity) hd.le,(div_lt_one hd).mpr (by exact_mod_cast hX)⟩

/-- The normalized quotient identity has an explicit nonnegative
finite-layer correction. -/
private theorem quotient_norm222 (b n z i : ℕ) (hn : 0 < n) :
    (quotient b n z i : ℚ) = (b:ℚ)*norm222 b n z i -
      norm222 b n z (i+1) - (b:ℚ)*norm222 b n z i/(n+i+1 : ℕ) := by
  let M:=n+i
  have hM : 0 < M := by dsimp [M];omega
  have hM1 : 0 < M+1 := by omega
  have hEq : rumorSeq b n z (i+1)+(M+1)*quotient b n z i=b*rumorSeq b n z i := by
    dsimp [M,quotient]
    rw [rumorSeq]
    rw [show i+1+n=n+i+1 by omega]
    exact Nat.mod_add_div _ _
  have E : (rumorSeq b n z (i+1):ℚ)+((M:ℚ)+1)*(quotient b n z i : ℚ)=
      (b:ℚ)*(rumorSeq b n z i:ℚ) := by exact_mod_cast hEq
  have hMP : 0 < (M:ℚ) := by exact_mod_cast hM
  have hMP1 : 0 < (M:ℚ)+1 := by positivity
  unfold norm222
  rw [show n+(i+1)=M+1 by dsimp [M];omega,show n+i=M by rfl]
  push_cast
  field_simp [hMP.ne',hMP1.ne']
  linear_combination (M:ℚ)*E

private theorem correction_bound222 (b n z a i : ℕ) (hn : 0 < n) (ha : 0 < a) :
    0 ≤ (b:ℚ)*norm222 b n z (a+i)/(n+(a+i)+1 : ℕ) ∧
    (b:ℚ)*norm222 b n z (a+i)/(n+(a+i)+1 : ℕ) ≤ (b:ℚ)/(n+a+1 : ℕ) := by
  obtain ⟨h0,h1⟩ := norm_bound222 b n z (a+i) hn (by omega)
  have hD : 0 < ((n+(a+i)+1:ℕ):ℚ) := by positivity
  have hD0 : 0 < ((n+a+1:ℕ):ℚ) := by positivity
  have hOrder : ((n+a+1:ℕ):ℚ) ≤ ((n+(a+i)+1:ℕ):ℚ) := by exact_mod_cast (show n+a+1 ≤ n+(a+i)+1 by omega)
  refine ⟨div_nonneg (mul_nonneg (by positivity) h0) hD.le,?_⟩
  apply (div_le_div_iff₀ hD hD0).mpr
  have H := mul_le_mul_of_nonneg_left h1.le (show 0 ≤ (b:ℚ) by positivity)
  have J := mul_le_mul_of_nonneg_right H hD0.le
  have K := mul_le_mul_of_nonneg_left hOrder (show 0 ≤ (b:ℚ) by positivity)
  nlinarith only[J,K]

/-- At every window long enough for the period-one exclusion, a
nonterminating orbit must have a consecutive normalized jump of
size at least (1-b/(N+1))/(b+1), where N is the starting modulus.
The assertion is local in time and all-base. The hypothesis requires
only small adjacent jumps, not constant quotient digits. -/
private theorem jumps_constant_quotient222 (b n z a m : ℕ) (hb : 1 < b) (hn : 0 < n)
    (ha : 0 < a)
    (hSmall : ∀ i ≤ m+1,
      ((b:ℚ)+1)*|norm222 b n z (a+i+1)-norm222 b n z (a+i)|+
        (b:ℚ)/(n+a+1:ℕ) < 1) :
    ∀ i < m+1, quotient b n z (a+i+1)=quotient b n z (a+i) := by
  intro i hi
  let s0:=norm222 b n z (a+i)
  let s1:=norm222 b n z (a+i+1)
  let s2:=norm222 b n z (a+i+1+1)
  let q0:=quotient b n z (a+i)
  let q1:=quotient b n z (a+i+1)
  let c0:ℚ:=(b:ℚ)*s0/(n+(a+i)+1:ℕ)
  let c1:ℚ:=(b:ℚ)*s1/(n+(a+i+1)+1:ℕ)
  let cap:ℚ:=(b:ℚ)/(n+a+1:ℕ)
  have E0 : (q0:ℚ)=(b:ℚ)*s0-s1-c0 := quotient_norm222 b n z (a+i) hn
  have E1 : (q1:ℚ)=(b:ℚ)*s1-s2-c1 := quotient_norm222 b n z (a+i+1) hn
  obtain ⟨c00,c01⟩:=
    correction_bound222 b n z a i hn ha
  obtain ⟨c10,c11⟩:=
    correction_bound222 b n z a (i+1) hn ha
  change 0 ≤ c0 at c00
  change c0 ≤ cap at c01
  have c10' : 0 ≤ c1 := by simpa only [c1,s1,Nat.add_assoc] using c10
  have c11' : c1 ≤ cap := by simpa only [c1,s1,cap,Nat.add_assoc] using c11
  have hS0 : ((b:ℚ)+1)*|s1-s0|+cap<1 := hSmall i (by omega)
  have hS1 : ((b:ℚ)+1)*|s2-s1|+cap<1 := by
    simpa only [s1,s2,cap,Nat.add_assoc] using hSmall (i+1) (by omega)
  have hSum : (b:ℚ)*|s1-s0|+|s2-s1|+cap < 1 := by
    rcases le_total |s1-s0| |s2-s1| with H|H
    · have J := mul_le_mul_of_nonneg_left H (show 0 ≤ (b:ℚ) by positivity)
      linarith only[J,hS1]
    · linarith only[H,hS0]
  change q1=q0
  by_contra hNe
  rcases lt_or_gt_of_ne hNe with hL|hG
  · have hOne : (1:ℚ) ≤ (q0:ℚ)-q1 := by
      have J : q1+1 ≤ q0 := by omega
      exact (le_sub_iff_add_le).mpr (by exact_mod_cast (show 1+q1 ≤ q0 by omega))
    have K := mul_le_mul_of_nonneg_left (neg_le_abs (s1-s0)) (show 0 ≤ (b:ℚ) by positivity)
    linarith only[E0,E1,c00,c11',K,le_abs_self (s2-s1),hOne,hSum]
  · have hOne : (1:ℚ) ≤ (q1:ℚ)-q0 := by
      exact (le_sub_iff_add_le).mpr (by exact_mod_cast (show 1+q0 ≤ q1 by omega))
    have K := mul_le_mul_of_nonneg_left (le_abs_self (s1-s0)) (show 0 ≤ (b:ℚ) by positivity)
    linarith only[E0,E1,c10',c01,K,neg_le_abs (s2-s1),hOne,hSum]


/-- Finite local version: a whole low-jump window contains a zero. -/
theorem small_jump_local222 (b n z a m : ℕ) (hb : 1 < b) (hn : 0 < n)
    (ha : 0 < a) (hpow : 2*(n+a+m+2) < b^m)
    (hSmall : ∀ i ≤ m+1,
      ((b:ℚ)+1)*|norm222 b n z (a+i+1)-norm222 b n z (a+i)|+
        (b:ℚ)/(n+a+1:ℕ) < 1) :
    ∃ i ≤ m+2, rumorSeq b n z (a+i)=0 := by
  exact local_long_lag_zero222 b n z a 1 m hb hn ha (by decide)
    (by simpa using hpow) (jumps_constant_quotient222 b n z a m hb hn ha hSmall)

theorem small_jump_zero222 (b n z a m : ℕ) (hb : 1 < b) (hn : 0 < n)
    (ha : 0 < a) (hpow : 2*(n+a+m+2) < b^m)
    (hSmall : ∀ i ≤ m+1,
      ((b:ℚ)+1)*|norm222 b n z (a+i+1)-norm222 b n z (a+i)|+
        (b:ℚ)/(n+a+1:ℕ) < 1) :
    ∃ k, rumorSeq b n z k=0 := by
  obtain ⟨i,_,hi⟩:=small_jump_local222 b n z a m hb hn ha hpow hSmall
  exact ⟨a+i,hi⟩

/-- Every such finite window either reaches zero or exhibits a
large adjacent normalized jump inside that window. -/
theorem jump_or_zero222 (b n z a m : ℕ) (hb : 1 < b) (hn : 0 < n)
    (ha : 0 < a) (hpow : 2*(n+a+m+2) < b^m) :
    (∃ i ≤ m+2, rumorSeq b n z (a+i)=0) ∨
    (∃ i ≤ m+1, 1 ≤ ((b:ℚ)+1)*|norm222 b n z (a+i+1)-norm222 b n z (a+i)|+
      (b:ℚ)/(n+a+1:ℕ)) := by
  by_cases H : ∃ i ≤ m+2, rumorSeq b n z (a+i)=0
  · exact Or.inl H
  · right
    by_contra! h
    exact H (small_jump_local222 b n z a m hb hn ha hpow h)

theorem survivor_jump222 (b n z a m : ℕ) (hb : 1 < b) (hn : 0 < n)
    (ha : 0 < a) (hpow : 2*(n+a+m+2) < b^m)
    (hSurvive : ∀ k, rumorSeq b n z k≠0) :
    ∃ i ≤ m+1, 1 ≤ ((b:ℚ)+1)*|norm222 b n z (a+i+1)-norm222 b n z (a+i)|+
      (b:ℚ)/(n+a+1:ℕ) := by
  by_contra! h
  obtain ⟨k,hk⟩:=small_jump_zero222 b n z a m hb hn ha hpow h
  exact hSurvive k hk

/-- A nonzero surviving orbit cannot stay in a narrow fixed rational
interval of normalized states even for a logarithmically sized late
window. -/
theorem narrow_band_zero222 (b n z a m : ℕ) (L U : ℚ)
    (hb : 1 < b) (hn : 0 < n) (ha : 0 < a)
    (hpow : 2*(n+a+m+2) < b^m)
    (hWidth : ((b:ℚ)+1)*(U-L)+(b:ℚ)/(n+a+1:ℕ)<1)
    (hBand : ∀ i ≤ m+2,L≤norm222 b n z (a+i) ∧ norm222 b n z (a+i)≤U) :
    ∃ k, rumorSeq b n z k=0 := by
  apply small_jump_zero222 b n z a m hb hn ha hpow
  intro i hi
  obtain ⟨l0,u0⟩:=hBand i (by omega)
  obtain ⟨l1,u1⟩:=hBand (i+1) (by omega)
  have H : |norm222 b n z (a+i+1)-norm222 b n z (a+i)| ≤ U-L := by
    apply abs_le.mpr
    rw [show a+(i+1)=a+i+1 by omega] at l1 u1
    constructor <;> linarith only[l0,u0,l1,u1]
  have J := mul_le_mul_of_nonneg_left H (show 0 ≤ (b:ℚ)+1 by positivity)
  linarith only[J,hWidth]

private theorem pow_four_mul222 (m : ℕ) (hm : 4 ≤ m) : 4*m ≤ (2:ℕ)^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : 4 ≤ m
    · have H := ih h
      rw [pow_succ]
      omega
    · have E : m=3 := by omega
      subst m
      decide

/-- In particular, no surviving orbit can eventually stay within
any fixed interval of normalized width strictly less than 1/(b+1).
This excludes every orbit having a normalized limit, without any
assumption that its quotient sequence is periodic. -/
theorem eventual_band_zero222 (b n z A : ℕ) (L U : ℚ)
    (hb : 1 < b) (hn : 0 < n)
    (hWidth : ((b:ℚ)+1)*(U-L)<1)
    (hBand : ∀ i ≥ A,L≤norm222 b n z i ∧ norm222 b n z i≤U) :
    ∃ k, rumorSeq b n z k=0 := by
  let δ:ℚ:=1-((b:ℚ)+1)*(U-L)
  have hδ : 0 < δ := by dsimp [δ];linarith only[hWidth]
  obtain ⟨K,hK⟩:=exists_nat_gt ((b:ℚ)/δ)
  let a:=A+K+1
  let M:=n+a
  let m:=M+4
  have ha : 0 < a := by dsimp [a];omega
  have hm : 4 ≤ m := by dsimp [m];omega
  have hPow := (pow_four_mul222 m hm).trans (Nat.pow_le_pow_left (show 2≤b by omega) m)
  have hPow' : 2*(n+a+m+2)<b^m := by dsimp [m,M] at hPow ⊢;omega
  have hK' : (b:ℚ)/δ < ((n+a+1:ℕ):ℚ) := hK.trans_le (by exact_mod_cast (show K≤n+a+1 by dsimp [a];omega))
  have H := (div_lt_iff₀ hδ).mp hK'
  have H' : (b:ℚ)/(n+a+1:ℕ) < δ := by
    apply (div_lt_iff₀ (show 0 < ((n+a+1:ℕ):ℚ) by positivity)).mpr
    simpa only [mul_comm] using H
  apply narrow_band_zero222 b n z a m L U hb hn ha hPow'
  · dsimp [δ] at H'
    linarith only[H']
  · intro i _
    exact hBand (a+i) (by dsimp [a];omega)


/-- For a finite real alphabet, all its nonzero transition defects
are separated from zero by a strictly positive margin. -/
private theorem finite_gap229 (F : Finset ℝ) :
    ∃ δ:ℝ,0<δ ∧ ∀ x∈F,x≠0→δ≤|x| := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert a F ha ih =>
    obtain ⟨δ,hδ,h⟩:=ih
    by_cases hz:a=0
    · refine ⟨δ,hδ,?_⟩
      intro x hx hn
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact (hn hz).elim
      · exact h x hx hn
    · refine ⟨min δ |a|,lt_min hδ (abs_pos.mpr hz),?_⟩
      intro x hx hn
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h x hx hn)

private noncomputable def defects229 (b : ℕ) (F : Finset ℝ) : Finset ℝ :=
  ((F.product F).product (Finset.range b)).image
    (fun p=> (b:ℝ)*p.1.1-p.1.2-(p.2:ℝ))

/-- The exact base-b transition on a finite alphabet forces
eventual digit periodicity. The only possible ambiguity in the
next label is between 0 and 1; each endpoint is absorbing and
therefore cannot obstruct eventual periodicity. -/
theorem finite_label_period229 (b : ℕ) (F : Finset ℝ) (u : ℕ→ℝ) (q : ℕ→ℕ)
    (hF : ∀ v∈F,0≤v ∧ v≤1) (hMem : ∀ i,u i∈F)
    (hQ : ∀ i,q i<b)
    (hEq : ∀ i,(b:ℝ)*u i-u (i+1)=(q i:ℝ)) :
    ∃ a p:ℕ,0<p ∧ ∀ i:ℕ,q (a+i+p)=q (a+i) := by
  have digit_eq (i j:ℕ) (h0:u i=u j) (h1:u (i+1)=u (j+1)) : q i=q j := by
    have E:=hEq i
    rw[h0,h1] at E
    have Z:(q i:ℝ)=(q j:ℝ):=E.symm.trans (hEq j)
    exact_mod_cast Z
  by_cases hEnd:∃ a:ℕ,u a=0 ∨ u a=1
  · obtain ⟨a,ha⟩:=hEnd
    have end_step (i:ℕ) (hi:u i=0 ∨ u i=1) : u (i+1)=u i := by
      obtain ⟨h0,h1⟩:=hF (u (i+1)) (hMem (i+1))
      have E:=hEq i
      have Q0 : 0≤(q i:ℝ):=by positivity
      have Q1 : (q i:ℝ)+1≤(b:ℝ):=by
        exact_mod_cast (show q i+1≤b by have H:=hQ i;omega)
      rcases hi with h|h
      · rw[h] at E ⊢
        simp only[mul_zero,zero_sub] at E
        linarith only[E,h0,Q0]
      · rw[h] at E ⊢
        simp only[mul_one] at E
        linarith only[E,h1,Q1]
    have hConst (k:ℕ) : u (a+k)=u a := by
      induction k with
      | zero=>simp
      | succ k ih =>
        rw[show a+(k+1)=a+k+1 by omega]
        exact (end_step (a+k) (by rwa[ih])).trans ih
    refine ⟨a,1,by decide,?_⟩
    intro i
    apply digit_eq
    · exact (hConst (i+1)).trans (hConst i).symm
    · have h1:=hConst (i+2)
      have h2:=hConst (i+1)
      rw[show a+i+1+1=a+(i+2) by omega,show a+i+1=a+(i+1) by omega]
      exact h1.trans h2.symm
  · have hInterior (i:ℕ) : 0<u i ∧ u i<1 := by
      obtain ⟨l,r⟩:=hF (u i) (hMem i)
      have h0:u i≠0:=fun h=>hEnd ⟨i,Or.inl h⟩
      have h1:u i≠1:=fun h=>hEnd ⟨i,Or.inr h⟩
      exact ⟨lt_of_le_of_ne l h0.symm,lt_of_le_of_ne r h1⟩
    have next_eq (i j:ℕ) (hSame:u i=u j) : u (i+1)=u (j+1) := by
      have E:=hEq i
      rw[hSame] at E
      have J:=hEq j
      obtain ⟨li,ri⟩:=hInterior (i+1)
      obtain ⟨lj,rj⟩:=hInterior (j+1)
      have hD:q i=q j:=by
        by_contra hn
        rcases lt_or_gt_of_ne hn with h|h
        · have K:(q i:ℝ)+1≤(q j:ℝ):=by exact_mod_cast (show q i+1≤q j by omega)
          linarith only[E,J,K,li,ri,lj,rj]
        · have K:(q j:ℝ)+1≤(q i:ℝ):=by exact_mod_cast (show q j+1≤q i by omega)
          linarith only[E,J,K,li,ri,lj,rj]
      rw[hD] at E
      linarith only[E,J]
    have hRepeat:∃ i j:ℕ,i<j ∧ u i=u j := by
      classical
      by_contra! h
      have hInj:Function.Injective u:=by
        intro i j hS
        by_contra hne
        rcases lt_or_gt_of_ne hne with l|r
        · exact h i j l hS
        · exact h j i r hS.symm
      have hSub : (Finset.range (F.card+1)).image u ⊆ F := by
        intro x hx
        obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
        exact hMem i
      have hCard:=Finset.card_le_card hSub
      rw[Finset.card_image_of_injective _ hInj,Finset.card_range] at hCard
      omega
    obtain ⟨a,j,haj,hSame⟩:=hRepeat
    let p:=j-a
    have hp:0<p:=by dsimp[p];omega
    have hJ:a+p=j:=by dsimp[p];omega
    have hPer (i:ℕ) : u (a+i+p)=u (a+i) := by
      induction i with
      | zero=>simpa only[add_zero,hJ] using hSame.symm
      | succ i ih=>
        have H:=next_eq (a+i+p) (a+i) ih
        rw[show a+(i+1)+p=a+i+p+1 by omega,show a+(i+1)=a+i+1 by omega]
        exact H
    refine ⟨a,p,hp,?_⟩
    intro i
    apply digit_eq _ _ (hPer i)
    have H:=hPer (i+1)
    rw[show a+(i+1)+p=a+i+p+1 by omega,show a+(i+1)=a+i+1 by omega] at H
    exact H

private def normR229 (b n z i:ℕ) : ℝ := (norm222 b n z i : ℝ)

private theorem quotient_real229 (b n z i:ℕ) (hn:0<n):
    (quotient b n z i:ℝ)=(b:ℝ)*normR229 b n z i-normR229 b n z (i+1)-
      (b:ℝ)*normR229 b n z i/(n+i+1:ℕ):=by
  unfold normR229
  exact_mod_cast quotient_norm222 b n z i hn

private theorem correction_real229 (b n z a i:ℕ) (hn:0<n) (ha:0<a):
    0≤(b:ℝ)*normR229 b n z (a+i)/(n+(a+i)+1:ℕ) ∧
    (b:ℝ)*normR229 b n z (a+i)/(n+(a+i)+1:ℕ)≤(b:ℝ)/(n+a+1:ℕ):=by
  obtain ⟨l,r⟩:=correction_bound222 b n z a i hn ha
  unfold normR229
  have Hr : (((b:ℚ)*norm222 b n z (a+i)/(n+(a+i)+1:ℕ):ℚ):ℝ)≤
      (((b:ℚ)/(n+a+1:ℕ):ℚ):ℝ):=by exact_mod_cast r
  push_cast at Hr
  exact ⟨by exact_mod_cast l,by simpa only[Nat.cast_add,Nat.cast_one] using Hr⟩

/-- A fixed finite approximation alphabet with a separation margin
forces the actual quotient digits (not just approximate digits) to
obey a deterministic finite transition system. -/
theorem finite_alphabet_shadow229 (b n z a:ℕ) (F:Finset ℝ) (ε δ:ℝ)
    (hb:1<b) (hn:0<n) (ha:0<a)
    (hε:0<ε) (hδ:0<δ)
    (hF:∀ v∈F,0≤v ∧ v≤1)
    (hGap:∀ v∈defects229 b F,v≠0→δ≤|v|)
    (hTol:((b:ℝ)+1)*ε+(b:ℝ)/(n+a+1:ℕ)<δ)
    (hNear:∀ i:ℕ,∃ v∈F,|normR229 b n z (a+i)-v|<ε):
    ∃ t p:ℕ,0<p ∧ ∀ i:ℕ,quotient b n z (a+t+i+p)=quotient b n z (a+t+i) := by
  classical
  choose u hMem hClose using hNear
  let q:=fun i:ℕ=>quotient b n z (a+i)
  have hQ (i:ℕ) : q i<b := by
    dsimp[q,quotient]
    apply (Nat.div_lt_iff_lt_mul (by omega:0<n+(a+i)+1)).mpr
    have hX:rumorSeq b n z (a+i)<n+(a+i)+1:=by
      obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero (show a+i≠0 by omega)
      rw[hj,rumorSeq]
      have H:=Nat.mod_lt (b*rumorSeq b n z j) (show 0<j+1+n by omega)
      omega
    simpa only[mul_comm b] using Nat.mul_lt_mul_of_pos_left hX (by omega:0<b)
  have hEq (i:ℕ) : (b:ℝ)*u i-u (i+1)=(q i:ℝ) := by
    let s0:=normR229 b n z (a+i)
    let s1:=normR229 b n z (a+i+1)
    let c:ℝ:=(b:ℝ)*s0/(n+(a+i)+1:ℕ)
    let v:ℝ:=(b:ℝ)*u i-u (i+1)-(q i:ℝ)
    have hV:v∈defects229 b F:=by
      unfold defects229
      exact Finset.mem_image.mpr ⟨((u i,u (i+1)),q i),
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hMem i,hMem (i+1)⟩,Finset.mem_range.mpr (hQ i)⟩,rfl⟩
    have hE:(q i:ℝ)=(b:ℝ)*s0-s1-c:=quotient_real229 b n z (a+i) hn
    obtain ⟨c0,c1⟩:=correction_real229 b n z a i hn ha
    change 0≤c at c0
    change c≤(b:ℝ)/(n+a+1:ℕ) at c1
    have h0:|s0-u i|<ε:=hClose i
    have h1:|s1-u (i+1)|<ε:=by simpa only[s1,Nat.add_assoc] using hClose (i+1)
    obtain ⟨l0,r0⟩:=abs_lt.mp h0
    obtain ⟨l1,r1⟩:=abs_lt.mp h1
    have hB:0<(b:ℝ):=by exact_mod_cast (show 0<b by omega)
    have L:=mul_lt_mul_of_pos_left l0 hB
    have R:=mul_lt_mul_of_pos_left r0 hB
    have hAbs:|v|<δ:=by
      apply abs_lt.mpr
      dsimp[v]
      constructor <;> linarith only[hE,c0,c1,L,R,l1,r1,hTol,show 0≤(b:ℝ)/(n+a+1:ℕ) by positivity]
    have hv0:v=0:=by
      by_contra H
      exact (not_lt_of_ge (hGap v hV H)) hAbs
    dsimp[v] at hv0
    linarith only[hv0]
  obtain ⟨t,p,hp,h⟩:=finite_label_period229 b F u q hF hMem hQ hEq
  refine ⟨t,p,hp,?_⟩
  intro i
  have H:=h i
  simpa only[q,Nat.add_assoc] using H

/-- A surviving normalized orbit cannot approach any finite set
of real numbers in [0,1]. This extends the one-band/one-limit
obstruction to arbitrary finite (even irrational) alphabets. -/
theorem eventual_finite_alphabet_zero229 (b n z:ℕ) (F:Finset ℝ)
    (hb:1<b) (hn:0<n)
    (hF:∀ v∈F,0≤v ∧ v≤1)
    (hNear:∀ ε:ℝ,0<ε→∃ A:ℕ,∀ i≥A,∃ v∈F,|normR229 b n z i-v|<ε):
    ∃ k,rumorSeq b n z k=0 := by
  obtain ⟨δ,hδ,hGap⟩:=finite_gap229 (defects229 b F)
  let ε:ℝ:=δ/(4*((b:ℝ)+1))
  have hε:0<ε:=by dsimp[ε];positivity
  have hE : ((b:ℝ)+1)*ε=δ/4:=by
    dsimp[ε]
    have hB:(b:ℝ)+1≠0:=by positivity
    field_simp
  obtain ⟨A,hA⟩:=hNear ε hε
  obtain ⟨K,hK⟩:=exists_nat_gt (2*(b:ℝ)/δ)
  let a:=A+K+1
  have ha:0<a:=by dsimp[a];omega
  have hK':2*(b:ℝ)/δ<((n+a+1:ℕ):ℝ):=hK.trans_le (by exact_mod_cast (show K≤n+a+1 by dsimp[a];omega))
  have H:2*(b:ℝ)<((n+a+1:ℕ):ℝ)*δ:=(div_lt_iff₀ hδ).mp hK'
  have hCap:(b:ℝ)/(n+a+1:ℕ)<δ/2:=by
    apply (div_lt_iff₀ (show 0<((n+a+1:ℕ):ℝ) by positivity)).mpr
    linarith only[H]
  have hTol:((b:ℝ)+1)*ε+(b:ℝ)/(n+a+1:ℕ)<δ:=by
    rw[hE]
    linarith only[hCap,hδ]
  have hNear':∀ i:ℕ,∃ v∈F,|normR229 b n z (a+i)-v|<ε:=by
    intro i
    exact hA (a+i) (by dsimp[a];omega)
  obtain ⟨t,p,hp,hPer⟩:=finite_alphabet_shadow229 b n z a F ε δ hb hn ha hε hδ hF hGap hTol hNear'
  let a':=a+t
  let m:=n+a'+2*p+4
  have hm:4 ≤ m:=by dsimp[m];omega
  have hPow:4*m≤b^m:=(pow_four_mul222 m hm).trans (Nat.pow_le_pow_left (show 2≤b by omega) m)
  have hBound:2*(n+a'+m+2*p)<b^m:=by dsimp[m] at hPow ⊢;omega
  apply long_lag_zero b n z a' p m hb hn (by dsimp[a'];omega) hp hBound
  intro i hi
  exact hPer i


/-- Real accumulation points, stated directly using arbitrarily late
normalized states. All such points lie in the compact unit interval. -/
private def normalizedCluster229 (b n z:ℕ) : Set ℝ :=
  {v | 0≤v ∧ v≤1 ∧ ∀ ε:ℝ,0<ε→∀ A:ℕ,∃ i≥A,|normR229 b n z i-v|<ε}

/-- Compactness turns a finite cluster set into the finite-alphabet
approximation hypothesis. Consequently a surviving rumor sequence
must have infinitely many distinct normalized accumulation points. -/
theorem finite_cluster_zero229 (b n z:ℕ) (hb:1<b) (hn:0<n)
    (hFinite:(normalizedCluster229 b n z).Finite) :
    ∃ k,rumorSeq b n z k=0 := by
  classical
  let F:=hFinite.toFinset
  have hF (v:ℝ) (hv:v∈F):0≤v ∧ v≤1:=by
    have H:v∈normalizedCluster229 b n z:=(Set.Finite.mem_toFinset hFinite).mp hv
    exact ⟨H.1,H.2.1⟩
  apply eventual_finite_alphabet_zero229 b n z F hb hn hF
  intro ε hε
  by_contra! h
  choose f hIndex hFar using h
  let u:=fun j:ℕ=>normR229 b n z (f (j+1))
  have hu (j:ℕ):u j∈Set.Icc (0:ℝ) 1:=by
    have hPos:0<f (j+1):=by have :=hIndex (j+1);omega
    obtain ⟨h0,h1⟩:=norm_bound222 b n z (f (j+1)) hn hPos
    change 0≤normR229 b n z (f (j+1)) ∧ normR229 b n z (f (j+1))≤1
    unfold normR229
    exact ⟨by exact_mod_cast h0,by exact_mod_cast h1.le⟩
  obtain ⟨v,hv,φ,hφ,hLim⟩:=(isCompact_Icc.isSeqCompact : IsSeqCompact (Set.Icc (0:ℝ) 1)) hu
  have hCluster:v∈normalizedCluster229 b n z:=by
    refine ⟨hv.1,hv.2,?_⟩
    intro η hη A
    obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hLim η hη
    let j:=N+A
    have H:=hN j (by dsimp[j];omega)
    have hJ:j≤φ j:=hφ.id_le j
    have hI:=hIndex (φ j+1)
    have hAj:A≤j:=by dsimp[j];omega
    have hI2:A≤φ j+1:=by omega
    refine ⟨f (φ j+1),hI2.trans hI,?_⟩
    simpa only[Function.comp_apply,u,Real.dist_eq] using H
  have hvF:v∈F:=(Set.Finite.mem_toFinset hFinite).mpr hCluster
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hLim ε hε
  have hNear:=hN N (by omega)
  have hClose:|normR229 b n z (f (φ N+1))-v|<ε:=by
    simpa only[Function.comp_apply,u,Real.dist_eq] using hNear
  exact (not_lt_of_ge (hFar (φ N+1) v hvF)) hClose

theorem survivor_infinite_cluster229 (b n z:ℕ) (hb:1<b) (hn:0<n)
    (hSurvive:∀ k,rumorSeq b n z k≠0) :
    ¬(normalizedCluster229 b n z).Finite := by
  intro H
  obtain ⟨k,hk⟩:=finite_cluster_zero229 b n z hb hn H
  exact hSurvive k hk

/-- For differences of three synchronized windows the affine
forcing cancels under arbitrary, not necessarily equal, offsets. -/
private theorem affine_three232 (b p r H : ℤ) (m:ℕ)
    (D E digit:ℕ→ℤ) (hb:1 < b) (hp:0 < p) (hr:0 < r)
    (hpH:p ≤ H) (hrH:r ≤ H) (hH:0 < H)
    (hBoundD:-H ≤ D m ∧ D m ≤ H) (hBoundE:-H ≤ E m ∧ E m ≤ H)
    (hstep:∀ i < m,D (i+1)=b*D i-p*digit i ∧ E (i+1)=b*E i-r*digit i)
    (hPow:2*H^2 < b^m) : r*D 0=p*E 0 := by
  let W:=fun i:ℕ=>r*D i-p*E i
  have hW (i:ℕ)(hi:i ≤ m): W i=b^i*W 0:=by
    induction i with
    | zero => simp
    | succ i ih =>
      have ⟨hD,hE⟩:=hstep i (by omega)
      have hR:W (i+1)=b*W i:=by dsimp[W];linear_combination r*hD-p*hE
      rw[hR,ih (by omega),pow_succ]
      ring
  have hD1:=mul_le_mul_of_nonneg_left hBoundD.1 hr.le
  have hD2:=mul_le_mul_of_nonneg_left hBoundD.2 hr.le
  have hE1:=mul_le_mul_of_nonneg_left hBoundE.1 hp.le
  have hE2:=mul_le_mul_of_nonneg_left hBoundE.2 hp.le
  have hpJ:=mul_le_mul_of_nonneg_right hpH hH.le
  have hrJ:=mul_le_mul_of_nonneg_right hrH hH.le
  have hWL:-2*H^2 ≤ W m:=by dsimp[W];nlinarith only[hD1,hE2,hpJ,hrJ]
  have hWU:W m ≤ 2*H^2:=by dsimp[W];nlinarith only[hD2,hE1,hpJ,hrJ]
  rw[hW m le_rfl] at hWL hWU
  have hBpow:0 < b^m:=pow_pos (by omega) _
  have hZ:W 0=0:=by
    by_contra hNe
    rcases lt_or_gt_of_ne hNe with hNeg|hPos
    · have hJ:=mul_le_mul_of_nonneg_left (show W 0 ≤ -1 by omega) hBpow.le
      linarith only[hJ,hWL,hPow]
    · have hJ:=mul_le_mul_of_nonneg_left (show 1 ≤ W 0 by omega) hBpow.le
      linarith only[hJ,hWU,hPow]
  dsimp[W] at hZ
  omega

/-- A negative normalized difference of at least one full offset
can never persist across a sufficiently long common digit word. -/
private theorem negative_difference232 (b p H:ℤ) (m:ℕ)
    (D digit:ℕ→ℤ) (hb:1 < b) (hp:0 < p) (hH:1 ≤ H)
    (hD:-H ≤ D m) (hInit:D 0 ≤ -p)
    (hDigit:∀ i < m,0 ≤ digit i)
    (hStep:∀ i < m,D (i+1)=b*D i-p*digit i)
    (hPow:2*H^2 < b^m) : False := by
  have hI(i:ℕ)(hi:i ≤ m):D i ≤ -p*b^i:=by
    induction i with
    | zero => simpa
    | succ i ih =>
      have hJ:=mul_le_mul_of_nonneg_left (ih (by omega)) (show 0 ≤ b by omega)
      have hQ:=mul_nonneg hp.le (hDigit i (by omega))
      have hR:=hStep i (by omega)
      rw[pow_succ]
      nlinarith only[hJ,hQ,hR]
  have hJ:=hI m le_rfl
  have hP0:0 < b^m:=pow_pos (by omega) _
  have hPP:=mul_le_mul_of_nonneg_right (show 1 ≤ p by omega) hP0.le
  have hH2:H ≤ H^2:=by nlinarith only[mul_nonneg (show 0 ≤ H by omega) (show 0 ≤ H-1 by omega)]
  nlinarith only[hD,hJ,hPP,hPow,hH2,hH]

/-- If two synchronized windows start with identical state and their
moduli differ by p, the scaled state-minus-difference grows at least
as b^i. The same proof allows a nonnegative constant correction,
needed for complementary states. -/
private theorem flat_difference232 (b M p H c:ℤ)(m:ℕ)
    (x D digit:ℕ→ℤ) (hb:1 < b)(hp:0 < p)(hH:1 ≤ H)(hpH:p ≤ H)
    (hc:0 ≤ c)
    (hM:∀ i ≤ m,0 ≤ M+i ∧ M+i ≤ H)
    (hBound:∀ i ≤ m,0 ≤ x i ∧ x i ≤ H ∧ -H ≤ D i ∧ D i ≤ H)
    (hDigit:∀ i < m,0 ≤ digit i)
    (hStep:∀ i < m,x (i+1)+(M+(i:ℤ)+1)*digit i=b*x i+c ∧
                   D (i+1)=b*D i-p*digit i)
    (hInit:D 0=0)(hPow:2*H^2 < b^m) : x 0=0 := by
  let W:=fun i:ℕ=>p*x i-(M+(i:ℤ))*D i
  have hDN (i:ℕ)(hi:i ≤ m):D i ≤ 0:=by
    induction i with
    | zero => omega
    | succ i ih =>
      have H1:=mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ b by omega) (ih (by omega))
      have H2:=mul_nonneg hp.le (hDigit i (by omega))
      have E: D (i+1)=b*D i-p*digit i:=(hStep i (by omega)).2
      linarith only[H1,H2,E]
  have hW0:W 0=p*x 0:=by simp[W,hInit]
  have hWstep (i:ℕ)(hi:i < m):W (i+1)=b*W i+p*c-b*D i:=by
    obtain ⟨hX,hD⟩:=hStep i hi
    dsimp[W]
    push_cast
    linear_combination p*hX-(M+(i:ℤ)+1)*hD
  have hGrow (i:ℕ)(hi:i ≤ m):b^i*(p*x 0) ≤ W i:=by
    induction i with
    | zero => simp[hW0]
    | succ i ih =>
      have H:=mul_le_mul_of_nonneg_left (ih (by omega)) (show 0 ≤ b by omega)
      have H1:=mul_nonneg hp.le hc
      have H2:=mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ b by omega) (hDN i (by omega))
      have E:=hWstep i (by omega)
      rw[pow_succ]
      nlinarith only[H,H1,H2,E]
  obtain ⟨hx0,hxH,hDlo,hDhi⟩:=hBound m le_rfl
  obtain ⟨hM0,hMH⟩:=hM m le_rfl
  have J1:=mul_le_mul hpH hxH hx0 (show 0 ≤ H by omega)
  have J2:=mul_le_mul_of_nonneg_left hDlo hM0
  have J3:=mul_le_mul_of_nonneg_right hMH (show 0 ≤ H by omega)
  have hWb:W m ≤ 2*H^2:=by dsimp[W];nlinarith only[J1,J2,J3]
  by_contra hN
  have hx00:0 < x 0:=by have :=(hBound 0 (by omega)).1;omega
  have hpx:1 ≤ p*x 0:=by have :=mul_pos hp hx00;omega
  have H1:=mul_le_mul_of_nonneg_left hpx (show 0 ≤ b^m by positivity)
  have H2:=hGrow m le_rfl
  linarith only[H1,H2,hWb,hPow]

/-- The synchronized word obstruction. The three offsets need not
form an arithmetic progression. Coprimality converts the exact
collinearity relation to an integer slope; both endpoint slopes
are ruled out by the state or its complement. -/
theorem arbitrary_three_window_zero232 (b M p r m:ℕ)
    (u v w digit:ℕ→ℤ) (hb:1 < b) (hM:0 < M) (hp:0 < p)
    (hpr:p < r) (hCop:p.Coprime r)
    (hBound:∀ i ≤ m,0 ≤ u i ∧ u i < (M:ℤ)+i ∧ 0 ≤ v i ∧ v i < (M:ℤ)+p+i ∧
       0 ≤ w i ∧ w i < (M:ℤ)+r+i)
    (hDigit:∀ i < m,0 ≤ digit i ∧ digit i < (b:ℤ))
    (hStep:∀ i < m,
      u (i+1)+((M:ℤ)+i+1)*digit i=(b:ℤ)*u i ∧
      v (i+1)+((M:ℤ)+p+i+1)*digit i=(b:ℤ)*v i ∧
      w (i+1)+((M:ℤ)+r+i+1)*digit i=(b:ℤ)*w i)
    (hPow:2*(M+r+m)^2 < b^m) : u 0=0 := by
  let H:ℤ:=(M:ℤ)+r+m
  let D:=fun i:ℕ=>v i-u i
  let E:=fun i:ℕ=>w i-u i
  let DU:=fun i:ℕ=>(p:ℤ)-D i
  let U:=fun i:ℕ=>(M:ℤ)+i-u i
  let Q:=fun i:ℕ=>(b:ℤ)-1-digit i
  have hHI:1 ≤ H:=by dsimp[H];omega
  have hbI:1 < (b:ℤ):=by exact_mod_cast hb
  have hpI:0 < (p:ℤ):=by exact_mod_cast hp
  have hrI:0 < (r:ℤ):=by exact_mod_cast (show 0 < r by omega)
  have hpH:(p:ℤ) ≤ H:=by dsimp[H];omega
  have hrH:(r:ℤ) ≤ H:=by dsimp[H];omega
  have hPowI:2*H^2 < (b:ℤ)^m:=by dsimp[H];exact_mod_cast hPow
  have hDstep (i:ℕ)(hi:i < m):D (i+1)=(b:ℤ)*D i-p*digit i ∧
      E (i+1)=(b:ℤ)*E i-r*digit i:=by
    obtain ⟨hU,hV,hW⟩:=hStep i hi
    dsimp[D,E]
    exact ⟨by linear_combination hV-hU,by linear_combination hW-hU⟩
  have hDUstep (i:ℕ)(hi:i < m):DU (i+1)=(b:ℤ)*DU i-p*Q i:=by
    dsimp[DU,Q]
    linear_combination -(hDstep i hi).1
  have hUstep (i:ℕ)(hi:i < m):U (i+1)+((M:ℤ)+i+1)*Q i=(b:ℤ)*U i+b:=by
    dsimp[U,Q]
    push_cast
    linear_combination -(hStep i hi).1
  have hDB (i:ℕ)(hi:i ≤ m):-H ≤ D i ∧ D i ≤ H:=by
    obtain ⟨hu0,hu1,hv0,hv1,hw0,hw1⟩:=hBound i hi
    dsimp[D,H]
    omega
  have hEB (i:ℕ)(hi:i ≤ m):-H ≤ E i ∧ E i ≤ H:=by
    obtain ⟨hu0,hu1,hv0,hv1,hw0,hw1⟩:=hBound i hi
    dsimp[E,H]
    omega
  have hDUB (i:ℕ)(hi:i ≤ m):-H ≤ DU i ∧ DU i ≤ H:=by
    obtain ⟨hu0,hu1,hv0,hv1,hw0,hw1⟩:=hBound i hi
    dsimp[DU,D,H]
    omega
  have hCoord:=affine_three232 (b:ℤ) (p:ℤ) (r:ℤ) H m D E digit hbI hpI hrI hpH hrH
    (by omega) (hDB m le_rfl) (hEB m le_rfl) hDstep hPowI
  have hBez : (1:ℤ)=(p:ℤ)*Nat.gcdA p r+(r:ℤ)*Nat.gcdB p r := by
    have hG:=Nat.gcd_eq_gcd_ab p r
    rw[hCop.gcd_eq_one] at hG
    exact hG
  let k:=Nat.gcdA p r*D 0+Nat.gcdB p r*E 0
  have hK:D 0=(p:ℤ)*k:=by
    dsimp[k]
    linear_combination D 0*hBez+Nat.gcdB p r*hCoord
  have hLow:0 ≤ k:=by
    by_contra! h
    have hJ:=mul_le_mul_of_nonneg_left (show k≤-1 by omega) hpI.le
    have hD0:D 0≤-(p:ℤ):=by linarith only[hK,hJ]
    exact negative_difference232 b p H m D digit hbI hpI hHI (hDB m le_rfl).1
      hD0 (fun i hi=>(hDigit i hi).1) (fun i hi=>(hDstep i hi).1) hPowI
  have hHigh:k ≤ 1:=by
    by_contra! h
    have hJ:=mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) hpI.le
    have hD0:DU 0≤-(p:ℤ):=by dsimp[DU];linarith only[hK,hJ]
    exact negative_difference232 b p H m DU Q hbI hpI hHI (hDUB m le_rfl).1
      hD0 (fun i hi=>by dsimp[Q];have :=(hDigit i hi).2;omega) hDUstep hPowI
  have hMB (i:ℕ)(hi:i ≤ m):0 ≤ (M:ℤ)+i ∧ (M:ℤ)+i ≤ H:=by dsimp[H];omega
  rcases (show k=0 ∨ k=1 by omega) with hk|hk
  · have hD0:D 0=0:=by rw[hK,hk,mul_zero]
    apply flat_difference232 b M p H 0 m u D digit hbI hpI hHI hpH (by decide)
      hMB _ (fun i hi=>(hDigit i hi).1) _ hD0 hPowI
    · intro i hi
      obtain ⟨hu,hu',_,_,_,_⟩:=hBound i hi
      exact ⟨hu,by dsimp[H];omega,(hDB i hi).1,(hDB i hi).2⟩
    · intro i hi
      exact ⟨by simpa using (hStep i hi).1,(hDstep i hi).1⟩
  · have hD0:DU 0=0:=by dsimp[DU];rw[hK,hk,mul_one,sub_self]
    have hZero:=flat_difference232 b M p H b m U DU Q hbI hpI hHI hpH (by omega)
      hMB (fun i hi=>by
        obtain ⟨hu,hu',_,_,_,_⟩:=hBound i hi
        exact ⟨by dsimp[U];omega,by dsimp[U,H];omega,(hDUB i hi).1,(hDUB i hi).2⟩)
      (fun i hi=>by dsimp[Q];have :=(hDigit i hi).2;omega)
      (fun i hi=>⟨hUstep i hi,hDUstep i hi⟩) hD0 hPowI
    have hU0:0 < U 0:=by
      have J:=(hBound 0 (by omega)).2.1
      dsimp[U]
      omega
    omega
/-- If the common denominator of the synchronized affine slope has
only base-b prime factors, those factors can disappear after a
finite number of shared digits. Integer interpolation creates a
virtual window at unit offset, even when neither physical offset
is coprime to the other. -/
private def virtualSlope232 (b k:ℤ)(digit:ℕ→ℤ)(t:ℕ):ℕ→ℤ
  | 0 => k
  | i+1 => b*virtualSlope232 b k digit t i-digit (t+i)

theorem smooth_three_window_zero232 (b M p r t m:ℕ)
    (u v w digit:ℕ→ℤ) (hb:1 < b) (hM:0 < M) (hp:0 < p)
    (hpr:p < r) (hsmooth:p.gcd r ∣ b^t)
    (hBound:∀ i ≤ t+m,0 ≤ u i ∧ u i < (M:ℤ)+i ∧ 0 ≤ v i ∧ v i < (M:ℤ)+p+i ∧
       0 ≤ w i ∧ w i < (M:ℤ)+r+i)
    (hDigit:∀ i < t+m,0 ≤ digit i ∧ digit i < (b:ℤ))
    (hStep:∀ i < t+m,
      u (i+1)+((M:ℤ)+i+1)*digit i=(b:ℤ)*u i ∧
      v (i+1)+((M:ℤ)+p+i+1)*digit i=(b:ℤ)*v i ∧
      w (i+1)+((M:ℤ)+r+i+1)*digit i=(b:ℤ)*w i)
    (hPow:2*(M+r+t+m)^2 < b^m) : u t=0 := by
  let T:=t+m
  let H:ℤ:=(M:ℤ)+r+t+m
  let D:=fun i:ℕ=>v i-u i
  let E:=fun i:ℕ=>w i-u i
  have hbI:1 < (b:ℤ):=by exact_mod_cast hb
  have hpI:0 < (p:ℤ):=by exact_mod_cast hp
  have hrI:0 < (r:ℤ):=by exact_mod_cast (show 0 < r by omega)
  have hpH:(p:ℤ) ≤ H:=by dsimp[H];omega
  have hrH:(r:ℤ) ≤ H:=by dsimp[H];omega
  have hH:0 < H:=by dsimp[H];omega
  have hPowI:2*H^2 < (b:ℤ)^m:=by dsimp[H];exact_mod_cast hPow
  have hPowT:2*H^2 < (b:ℤ)^T:=by
    have H1: b^m ≤ b^T:=Nat.pow_le_pow_right (by omega:0 < b) (by dsimp[T];omega)
    exact hPowI.trans_le (by exact_mod_cast H1)
  have hDstep (i:ℕ)(hi:i < T):D (i+1)=(b:ℤ)*D i-p*digit i ∧
      E (i+1)=(b:ℤ)*E i-r*digit i:=by
    obtain ⟨hU,hV,hW⟩:=hStep i hi
    dsimp[D,E]
    exact ⟨by linear_combination hV-hU,by linear_combination hW-hU⟩
  have hDB:-H ≤ D T ∧ D T ≤ H:=by
    obtain ⟨hu0,hu1,hv0,hv1,hw0,hw1⟩:=hBound T le_rfl
    dsimp[D,H,T] at *
    omega
  have hEB:-H ≤ E T ∧ E T ≤ H:=by
    obtain ⟨hu0,hu1,hv0,hv1,hw0,hw1⟩:=hBound T le_rfl
    dsimp[E,H,T] at *
    omega
  have hCoord:=affine_three232 (b:ℤ) (p:ℤ) (r:ℤ) H T D E digit hbI hpI hrI hpH hrH
    hH hDB hEB hDstep hPowT
  let J:=Nat.gcdA p r*D 0+Nat.gcdB p r*E 0
  have hG:((p.gcd r:ℕ):ℤ)*E 0=(r:ℤ)*J:=by
    dsimp[J]
    linear_combination E 0*Nat.gcd_eq_gcd_ab p r-Nat.gcdA p r*hCoord
  obtain ⟨k,hk⟩:=hsmooth
  have hBpow:(b:ℤ)^t=((p.gcd r:ℕ):ℤ)*k:=by exact_mod_cast hk
  have hDiv0:(r:ℤ)∣(b:ℤ)^t*E 0:=by
    refine ⟨(k:ℤ)*J,?_⟩
    rw[hBpow]
    linear_combination (k:ℤ)*hG
  have hEDiv(i:ℕ)(hi:i ≤ T):(r:ℤ)∣E i-(b:ℤ)^i*E 0:=by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨j,hj⟩:=ih (by omega)
      have hR: E (i+1)=(b:ℤ)*E i-r*digit i:=(hDstep i (by omega)).2
      refine ⟨(b:ℤ)*j-digit i,?_⟩
      rw[pow_succ]
      linear_combination hR+(b:ℤ)*hj
  obtain ⟨l,hl⟩:=hEDiv t (by dsimp[T];omega)
  obtain ⟨j,hj⟩:=hDiv0
  let k0:=l+j
  have hK0:E t=(r:ℤ)*k0:=by dsimp[k0];linear_combination hl+hj
  let slope:=virtualSlope232 (b:ℤ) k0 digit t
  have hSlope (i:ℕ)(hi:i ≤ m):E (t+i)=(r:ℤ)*slope i:=by
    induction i with
    | zero => simpa [slope,virtualSlope232] using hK0
    | succ i ih =>
      have hR: E (t+i+1)=(b:ℤ)*E (t+i)-r*digit (t+i):=
        (hDstep (t+i) (by dsimp[T];omega)).2
      rw[show t+(i+1)=t+i+1 by omega,hR,ih (by omega)]
      change _=(r:ℤ)*virtualSlope232 (b:ℤ) k0 digit t (i+1)
      rw[virtualSlope232]
      ring
  let U:=fun i:ℕ=>u (t+i)
  let V:=fun i:ℕ=>u (t+i)+slope i
  let W:=fun i:ℕ=>w (t+i)
  let Q:=fun i:ℕ=>digit (t+i)
  have hB (i:ℕ)(hi:i ≤ m):0 ≤ U i ∧ U i < ((M+t:ℕ):ℤ)+i ∧
      0 ≤ V i ∧ V i < ((M+t:ℕ):ℤ)+1+i ∧
      0 ≤ W i ∧ W i < ((M+t:ℕ):ℤ)+r+i:=by
    obtain ⟨hu0,hu1,hv0,hv1,hw0,hw1⟩:=hBound (t+i) (by omega)
    have hId:(r:ℤ)*V i=((r:ℤ)-1)*U i+W i:=by
      have K:=hSlope i hi
      dsimp[E] at K
      dsimp[V,U,W]
      linear_combination -K
    have hR1:0 < ((r:ℤ)-1):=by omega
    have hu01:0 ≤ U i:=hu0
    have hw01:0 ≤ W i:=hw0
    have L:=mul_nonneg hR1.le hu01
    have hV0:0 ≤ V i:=by
      by_contra! h
      have K:=mul_neg_of_pos_of_neg hrI h
      linarith only[K,hId,L,hw01]
    have hu11:U i < ((M+t:ℕ):ℤ)+i:=by dsimp[U];push_cast;push_cast at hu1;linarith
    have hw11:W i < ((M+t:ℕ):ℤ)+r+i:=by dsimp[W];push_cast;push_cast at hw1;linarith
    have L1:=mul_lt_mul_of_pos_left hu11 hR1
    have hV1:V i < ((M+t:ℕ):ℤ)+1+i:=by
      by_contra! h
      have K:=mul_le_mul_of_nonneg_left h hrI.le
      nlinarith only[K,hId,L1,hw11]
    exact ⟨hu01,hu11,hV0,hV1,hw01,hw11⟩
  have hS (i:ℕ)(hi:i < m):
      U (i+1)+(((M+t:ℕ):ℤ)+i+1)*Q i=(b:ℤ)*U i ∧
      V (i+1)+(((M+t:ℕ):ℤ)+1+i+1)*Q i=(b:ℤ)*V i ∧
      W (i+1)+(((M+t:ℕ):ℤ)+r+i+1)*Q i=(b:ℤ)*W i:=by
    obtain ⟨hU,hV,hW⟩:=hStep (t+i) (by omega)
    have hSlopeStep:slope (i+1)=(b:ℤ)*slope i-Q i:=by rfl
    have hUS:U (i+1)+(((M+t:ℕ):ℤ)+i+1)*Q i=(b:ℤ)*U i:=by
      dsimp[U,Q]
      push_cast
      convert hU using 1 <;> push_cast <;> ring_nf <;> omega
    have hWS:W (i+1)+(((M+t:ℕ):ℤ)+r+i+1)*Q i=(b:ℤ)*W i:=by
      dsimp[W,Q]
      push_cast
      convert hW using 1 <;> push_cast <;> ring_nf <;> omega
    refine ⟨hUS,?_,hWS⟩
    have hUS':u (t+(i+1))+(((M+t:ℕ):ℤ)+i+1)*Q i=(b:ℤ)*u (t+i):=hUS
    dsimp[V]
    push_cast at hUS' ⊢
    linear_combination hUS'+hSlopeStep
  have hZero:=arbitrary_three_window_zero232 b (M+t) 1 r m U V W Q hb
    (by omega) (by decide) (by omega) (by simp) hB
    (fun i hi=>hDigit (t+i) (by omega)) hS
    (by rw[show M+t+r+m=M+r+t+m by omega];exact hPow)
  simpa[U] using hZero


/-- The base-smooth offset gcd generalization for the actual orbit. -/
theorem smooth_repeat_zero232 (b n z a p r t m:ℕ)
    (hb:1 < b)(hn:0 < n)(ha:0 < a)(hp:0 < p)(hpr:p < r)
    (hsmooth:p.gcd r ∣ b^t)(hPow:2*(n+a+r+t+m)^2 < b^m)
    (hRepeat:∀ i < t+m,quotient b n z (a+p+i)=quotient b n z (a+i) ∧
                       quotient b n z (a+r+i)=quotient b n z (a+i)) :
    rumorSeq b n z (a+t)=0 := by
  let u:=fun i:ℕ=>(rumorSeq b n z (a+i):ℤ)
  let v:=fun i:ℕ=>(rumorSeq b n z (a+p+i):ℤ)
  let w:=fun i:ℕ=>(rumorSeq b n z (a+r+i):ℤ)
  let digit:=fun i:ℕ=>(quotient b n z (a+i):ℤ)
  have hB (j:ℕ)(hj:0 < j):rumorSeq b n z j < n+j:=by
    obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw[hk,rumorSeq]
    have H:=Nat.mod_lt (b*rumorSeq b n z k) (show 0 < k+1+n by omega)
    omega
  have hStep (j:ℕ):(rumorSeq b n z (j+1):ℤ)+((n:ℤ)+j+1)*quotient b n z j=
      (b:ℤ)*rumorSeq b n z j:=by
    have H:rumorSeq b n z (j+1)+(n+j+1)*quotient b n z j=b*rumorSeq b n z j:=by
      dsimp[quotient]
      rw[rumorSeq,show j+1+n=n+j+1 by omega]
      exact Nat.mod_add_div _ _
    exact_mod_cast H
  have hQ(i:ℕ):quotient b n z (a+i) < b:=by
    dsimp[quotient]
    apply (Nat.div_lt_iff_lt_mul (by omega:0 < n+(a+i)+1)).mpr
    simpa only[mul_comm b] using Nat.mul_lt_mul_of_pos_left (show rumorSeq b n z (a+i) < n+(a+i)+1 by
      have :=hB (a+i) (by omega);omega) (by omega:0 < b)
  have hBound (i:ℕ)(hi:i ≤ t+m):0 ≤ u i ∧ u i < ((n+a:ℕ):ℤ)+i ∧
      0 ≤ v i ∧ v i < ((n+a:ℕ):ℤ)+p+i ∧
      0 ≤ w i ∧ w i < ((n+a:ℕ):ℤ)+r+i := by
    have h1:=hB (a+i) (by omega)
    have h2:=hB (a+p+i) (by omega)
    have h3:=hB (a+r+i) (by omega)
    dsimp[u,v,w]
    exact ⟨by positivity,by exact_mod_cast (by omega:rumorSeq b n z (a+i) < n+a+i),
      by positivity,by exact_mod_cast (by omega:rumorSeq b n z (a+p+i) < n+a+p+i),
      by positivity,by exact_mod_cast (by omega:rumorSeq b n z (a+r+i) < n+a+r+i)⟩
  have hDigit (i:ℕ)(hi:i < t+m):0 ≤ digit i ∧ digit i < (b:ℤ):=by
    dsimp[digit]
    exact ⟨by positivity,by exact_mod_cast hQ i⟩
  have hSteps (i:ℕ)(hi:i < t+m):
      u (i+1)+(((n+a:ℕ):ℤ)+(i:ℤ)+1)*digit i=(b:ℤ)*u i ∧
      v (i+1)+(((n+a:ℕ):ℤ)+(p:ℤ)+i+1)*digit i=(b:ℤ)*v i ∧
      w (i+1)+(((n+a:ℕ):ℤ)+(r:ℤ)+i+1)*digit i=(b:ℤ)*w i := by
    obtain ⟨hP,hR⟩:=hRepeat i hi
    have H1:=hStep (a+i)
    have H2:=hStep (a+p+i)
    have H3:=hStep (a+r+i)
    rw[hP] at H2
    rw[hR] at H3
    dsimp[u,v,w,digit]
    push_cast
    refine ⟨?_,?_,?_⟩
    · convert H1 using 1 <;> push_cast <;> ring_nf <;> omega
    · convert H2 using 1 <;> push_cast <;> ring_nf <;> omega
    · convert H3 using 1 <;> push_cast <;> ring_nf <;> omega
  have hU:=smooth_three_window_zero232 b (n+a) p r t m u v w digit hb
    (by omega) hp hpr hsmooth hBound hDigit hSteps (by simpa only[Nat.add_assoc] using hPow)
  change (rumorSeq b n z (a+t):ℤ)=0 at hU
  have H:(rumorSeq b n z (a+t):ℤ)=0:=hU
  exact_mod_cast H



/-- A common word of two windows forces the difference strictly
between zero and their offset, unless the lower window is zero.
The integral difference permits a unit rather than an offset-sized
margin in the exponential exclusion. -/
private theorem interior_difference233 (b M r H:ℤ)(m:ℕ)
    (x y q:ℕ→ℤ)(hb:1 < b)(hr:0 < r)(hH:1 ≤ H)
    (hM:∀ i ≤ m,0 ≤ M+i ∧ M+i+r ≤ H)
    (hB:∀ i ≤ m,0 ≤ x i ∧ x i < M+i ∧ 0 ≤ y i ∧ y i < M+i+r)
    (hQ:∀ i < m,0 ≤ q i ∧ q i < b)
    (hS:∀ i < m,x (i+1)+(M+i+1)*q i=b*x i ∧
                  y (i+1)+(M+i+r+1)*q i=b*y i)
    (hx:0 < x 0)(hp:2*H^2 < b^m):0 < y 0-x 0 ∧ y 0-x 0 < r := by
  let E:=fun i:ℕ=> y i-x i
  let F:=fun i:ℕ=> r-E i
  let U:=fun i:ℕ=> M+i-x i
  let Q:=fun i:ℕ=> b-1-q i
  have hrH:r ≤ H:=by have J:=hM 0 (by omega);norm_num at J;omega
  have hE (i:ℕ)(hi:i ≤ m):-H ≤ E i ∧ E i ≤ H ∧ -H ≤ F i ∧ F i ≤ H:=by
    obtain ⟨l,u⟩:=hM i hi
    obtain ⟨x0,x1,y0,y1⟩:=hB i hi
    dsimp[E,F]
    omega
  have hES(i:ℕ)(hi:i < m):E (i+1)=b*E i-r*q i:=by
    obtain ⟨A,B⟩:=hS i hi
    dsimp[E]
    linear_combination B-A
  have hFS(i:ℕ)(hi:i < m):F (i+1)=b*F i-r*Q i:=by
    dsimp[F,Q]
    linear_combination -(hES i hi)
  have hUS(i:ℕ)(hi:i < m):U (i+1)+(M+i+1)*Q i=b*U i+b:=by
    dsimp[U,Q]
    push_cast
    linear_combination -(hS i hi).1
  have hEn:0 ≤ E 0:=by
    by_contra! h
    exact negative_difference232 b 1 H m E (fun i=> r*q i) hb (by norm_num) hH
      (hE m le_rfl).1 (by omega) (fun i hi=> mul_nonneg hr.le (hQ i hi).1)
      (fun i hi=> by simpa using hES i hi) hp
  have hFn:0 ≤ F 0:=by
    by_contra! h
    exact negative_difference232 b 1 H m F (fun i=> r*Q i) hb (by norm_num) hH
      (hE m le_rfl).2.2.1 (by omega)
      (fun i hi=> mul_nonneg hr.le (by dsimp[Q];have J:=hQ i hi;omega))
      (fun i hi=> by simpa using hFS i hi) hp
  have hMB(i:ℕ)(hi:i ≤ m):0 ≤ M+i ∧ M+i ≤ H:=by have J:=hM i hi;omega
  have hEp:0 < E 0:=by
    by_contra! h
    have Z:=flat_difference232 b M r H 0 m x E q hb hr hH hrH (by norm_num)
      hMB (fun i hi=> by have A:=hB i hi;have B:=hE i hi;have C:=hMB i hi;omega)
      (fun i hi=> (hQ i hi).1) (fun i hi=> ⟨by simpa using (hS i hi).1,hES i hi⟩)
      (by omega) hp
    omega
  have hFp:0 < F 0:=by
    by_contra! h
    have Z:=flat_difference232 b M r H b m U F Q hb hr hH hrH (by omega)
      hMB (fun i hi=> by have A:=hB i hi;have B:=hE i hi;have C:=hMB i hi;dsimp[U];omega)
      (fun i hi=> by dsimp[Q];have J:=hQ i hi;omega)
      (fun i hi=> ⟨hUS i hi,hFS i hi⟩) (by omega) hp
    have A:=hB 0 (by omega)
    dsimp[U] at Z
    omega
  dsimp[E,F] at hEp hFp
  omega

/-- A long common quotient word at three offsets implies termination
when the gcd of their two gaps is small compared with the word.
No smoothness, factorization or overlap of the physical windows
is required: the Bezout slope is a finite rational state machine. -/
theorem small_gcd_repeat233 (b n z a p r m:ℕ)
    (hb:1 < b)(hn:0 < n)(ha:0 < a)(hp:0 < p)(hpr:p < r)
    (hPow:2*(n+a+r+2*(p.gcd r)+2*m)^2 < b^m)
    (hRep:∀ i < 2*(p.gcd r)+2*m,
      quotient b n z (a+p+i)=quotient b n z (a+i) ∧
      quotient b n z (a+r+i)=quotient b n z (a+i)):
    ∃ k ≤ 2*(p.gcd r)+2*m,rumorSeq b n z (a+k)=0 := by
  by_contra! hNo
  let d:=p.gcd r
  let T:=2*d+2*m
  let L:=2*d+m
  let M:=n+a
  let H:ℤ:=(M:ℤ)+r+T
  let u:=fun i:ℕ=> (rumorSeq b n z (a+i):ℤ)
  let v:=fun i:ℕ=> (rumorSeq b n z (a+p+i):ℤ)
  let w:=fun i:ℕ=> (rumorSeq b n z (a+r+i):ℤ)
  let q:=fun i:ℕ=> (quotient b n z (a+i):ℤ)
  let D:=fun i:ℕ=> v i-u i
  let E:=fun i:ℕ=> w i-u i
  have hd:0 < d:=Nat.gcd_pos_of_pos_left r hp
  have hdR:d ≤ r:=Nat.gcd_le_right p (by omega)
  have hbI:1 < (b:ℤ):=by exact_mod_cast hb
  have hrI:0 < (r:ℤ):=by exact_mod_cast (show 0 < r by omega)
  have hdI:0 < (d:ℤ):=by exact_mod_cast hd
  have hH:1 ≤ H:=by dsimp[H,M];omega
  have hPnat:2*(M+r+T)^2 < b^m:=by
    simpa [M,T,d,Nat.add_assoc] using hPow
  have hP:2*H^2 < (b:ℤ)^m:=by dsimp[H];exact_mod_cast hPnat
  have hBound (j:ℕ)(hj:0 < j):rumorSeq b n z j < n+j:=by
    obtain ⟨i,hi⟩:=Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw[hi,rumorSeq]
    have K:=Nat.mod_lt (b*rumorSeq b n z i) (show 0 < i+1+n by omega)
    omega
  have hB (i:ℕ):0 ≤ u i ∧ u i < (M:ℤ)+i ∧ 0 ≤ v i ∧ v i < (M:ℤ)+p+i ∧
      0 ≤ w i ∧ w i < (M:ℤ)+r+i:=by
    have A:=hBound (a+i) (by omega)
    have B:=hBound (a+p+i) (by omega)
    have C:=hBound (a+r+i) (by omega)
    dsimp[u,v,w,M]
    exact ⟨by positivity,by exact_mod_cast (by omega:rumorSeq b n z (a+i) < n+a+i),
      by positivity,by exact_mod_cast (by omega:rumorSeq b n z (a+p+i) < n+a+p+i),
      by positivity,by exact_mod_cast (by omega:rumorSeq b n z (a+r+i) < n+a+r+i)⟩
  have hStep(j:ℕ):(rumorSeq b n z (j+1):ℤ)+((n:ℤ)+j+1)*quotient b n z j=
      (b:ℤ)*rumorSeq b n z j:=by
    have K:rumorSeq b n z (j+1)+(n+j+1)*quotient b n z j=b*rumorSeq b n z j:=by
      dsimp[quotient]
      rw[rumorSeq,show j+1+n=n+j+1 by omega]
      exact Nat.mod_add_div _ _
    exact_mod_cast K
  have hQ(i:ℕ):0 ≤ q i ∧ q i < (b:ℤ):=by
    have K:quotient b n z (a+i) < b:=by
      dsimp[quotient]
      apply (Nat.div_lt_iff_lt_mul (by omega:0 < n+(a+i)+1)).mpr
      simpa only[mul_comm b] using Nat.mul_lt_mul_of_pos_left
        (show rumorSeq b n z (a+i) < n+(a+i)+1 by have :=hBound (a+i) (by omega);omega) (by omega:0 < b)
    exact ⟨by dsimp[q];positivity,by dsimp[q];exact_mod_cast K⟩
  have hS(i:ℕ)(hi:i < T):u (i+1)+((M:ℤ)+i+1)*q i=(b:ℤ)*u i ∧
      v (i+1)+((M:ℤ)+p+i+1)*q i=(b:ℤ)*v i ∧
      w (i+1)+((M:ℤ)+r+i+1)*q i=(b:ℤ)*w i:=by
    obtain ⟨A,B⟩:=hRep i hi
    have X:=hStep (a+i)
    have Y:=hStep (a+p+i)
    have Z:=hStep (a+r+i)
    rw[A] at Y
    rw[B] at Z
    dsimp[u,v,w,q,M]
    push_cast
    exact ⟨by convert X using 1 <;> push_cast <;> ring_nf <;> omega,
      by convert Y using 1 <;> push_cast <;> ring_nf <;> omega,
      by convert Z using 1 <;> push_cast <;> ring_nf <;> omega⟩
  have hDE(i:ℕ)(hi:i < T):D (i+1)=(b:ℤ)*D i-p*q i ∧ E (i+1)=(b:ℤ)*E i-r*q i:=by
    obtain ⟨A,B,C⟩:=hS i hi
    dsimp[D,E]
    exact ⟨by linear_combination B-A,by linear_combination C-A⟩
  have hDB:-H ≤ D T ∧ D T ≤ H:=by have B:=hB T;dsimp[D,H];omega
  have hEB:-H ≤ E T ∧ E T ≤ H:=by have B:=hB T;dsimp[E,H];omega
  have hPT:2*H^2 < (b:ℤ)^T:=by
    have K:b^m ≤ b^T:=Nat.pow_le_pow_right (by omega:0 < b) (by dsimp[T];omega)
    exact hP.trans_le (by exact_mod_cast K)
  have hC0:=affine_three232 (b:ℤ) (p:ℤ) (r:ℤ) H T D E q hbI
    (by exact_mod_cast hp) hrI (by dsimp[H];omega) (by dsimp[H];omega)
    (by omega) hDB hEB hDE hPT
  have hC(i:ℕ)(hi:i ≤ T):(r:ℤ)*D i=p*E i:=by
    induction i with
    | zero=> exact hC0
    | succ i ih=>
      obtain ⟨A,B⟩:=hDE i (by omega)
      linear_combination (r:ℤ)*A-(p:ℤ)*B+(b:ℤ)*ih (by omega)
  have hIn(i:ℕ)(hi:i ≤ L):0 < E i ∧ E i < (r:ℤ):=by
    apply interior_difference233 (b:ℤ) ((M:ℤ)+i) r H m
      (fun j=> u (i+j)) (fun j=> w (i+j)) (fun j=> q (i+j)) hbI hrI hH
    · intro j hj
      dsimp[H,L,T] at *
      push_cast
      omega
    · intro j hj
      have K:=hB (i+j)
      push_cast at K
      exact ⟨K.1,by omega,K.2.2.2.2.1,by omega⟩
    · intro j _
      exact hQ (i+j)
    · intro j hj
      obtain ⟨A,_,C⟩:=hS (i+j) (by dsimp[L,T] at *;omega)
      rw[show i+(j+1)=i+j+1 by omega]
      push_cast at A C
      exact ⟨by convert A using 1 <;> ring,by convert C using 1 <;> ring⟩
    · dsimp[u]
      exact_mod_cast Nat.pos_of_ne_zero (hNo i (by dsimp[L,d] at hi;omega))
    · exact hP
  let K:=fun i:ℕ=> Nat.gcdA p r*D i+Nat.gcdB p r*E i
  have hK(i:ℕ)(hi:i ≤ L):(d:ℤ)*E i=(r:ℤ)*K i:=by
    dsimp[d,K]
    linear_combination E i*Nat.gcd_eq_gcd_ab p r-Nat.gcdA p r*hC i (by dsimp[L,T] at *;omega)
  have hKB(i:ℕ)(hi:i ≤ L):0 < K i ∧ K i < (d:ℤ):=by
    have A:=hIn i hi
    have B:=hK i hi
    constructor
    · by_contra! h
      nlinarith only[mul_pos hdI A.1,mul_nonpos_of_nonneg_of_nonpos hrI.le h,B]
    · by_contra! h
      nlinarith only[mul_lt_mul_of_pos_left A.2 hdI,mul_le_mul_of_nonneg_left h hrI.le,B]
  classical
  have hRepK:∃ i j:ℕ,i < j ∧ j ≤ d ∧ K i=K j:=by
    by_contra! h
    have hMap (i:ℕ)(hi:i < d+1):(K i).toNat < d:=by
      have B:=hKB i (by dsimp[L];omega)
      omega
    have hSub:(Finset.range (d+1)).image (fun i=> (K i).toNat) ⊆ Finset.range d:=by
      intro x hx
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (hMap i (Finset.mem_range.mp hi))
    have hInj:Set.InjOn (fun i=> (K i).toNat) ↑(Finset.range (d+1)):=by
      intro i hi j hj hEq
      have H1: i < d+1:=Finset.mem_range.mp hi
      have H2: j < d+1:=Finset.mem_range.mp hj
      have A:=hKB i (by dsimp[L];omega)
      have B:=hKB j (by dsimp[L];omega)
      change (K i).toNat=(K j).toNat at hEq
      have E:K i=K j:=by omega
      by_contra hNe
      rcases lt_or_gt_of_ne hNe with hL|hR
      · exact h i j hL (by omega) E
      · exact h j i hR (by omega) E.symm
    have C:=Finset.card_le_card hSub
    rw[Finset.card_image_of_injOn hInj,Finset.card_range,Finset.card_range] at C
    omega
  obtain ⟨i,j,hij,hj,hSame⟩:=hRepK
  let s:=j-i
  have hs:0 < s:=by dsimp[s];omega
  have hIJ:i+s=j:=by dsimp[s];omega
  have hE0:E (i+s)=E i:=by
    have A:=hK i (by dsimp[L];omega)
    have B:=hK j (by dsimp[L];omega)
    rw[hSame] at A
    rw[hIJ]
    nlinarith only[A,B,hdI]
  have hNext (k l:ℕ)(hk:k < L)(hl:l < L)(hSame:E k=E l):
      E (k+1)=E (l+1) ∧ q k=q l:=by
    have A:=(hDE k (by dsimp[L,T] at *;omega)).2
    have B:=(hDE l (by dsimp[L,T] at *;omega)).2
    rw[hSame] at A
    have C:=hIn (k+1) (by omega)
    have F:=hIn (l+1) (by omega)
    have hq:q k=q l:=by
      by_contra hNe
      rcases lt_or_gt_of_ne hNe with x|y
      · have J:=mul_le_mul_of_nonneg_left (show q k+1 ≤ q l by omega) hrI.le
        nlinarith only[A,B,C.1,C.2,F.1,F.2,J]
      · have J:=mul_le_mul_of_nonneg_left (show q l+1 ≤ q k by omega) hrI.le
        nlinarith only[A,B,C.1,C.2,F.1,F.2,J]
    exact ⟨by rw[hq] at A;linarith,hq⟩
  have hPer(k:ℕ)(hk:i+s+k ≤ L):E (i+s+k)=E (i+k):=by
    induction k with
    | zero=> simpa using hE0
    | succ k ih=>
      have J:=(hNext (i+s+k) (i+k) (by omega) (by omega) (ih (by omega))).1
      simpa only[show i+s+(k+1)=i+s+k+1 by omega,show i+(k+1)=i+k+1 by omega] using J
  have hLag(k:ℕ)(hk:k < m+s):quotient b n z (a+i+k+s)=quotient b n z (a+i+k):=by
    have J:=(hNext (i+s+k) (i+k)
      (by dsimp[L,s] at *;omega) (by dsimp[L,s] at *;omega)
      (hPer k (by dsimp[L,s] at *;omega))).2
    dsimp[q] at J
    rw[show a+i+k+s=a+(i+s+k) by omega,show a+i+k=a+(i+k) by omega]
    exact_mod_cast J
  have hPowLag:2*(n+(a+i)+m+2*s) < b^m:=by
    have A:n+(a+i)+m+2*s ≤ n+a+r+2*d+2*m:=by dsimp[s];omega
    have B:n+a+r+2*d+2*m ≤ (n+a+r+2*d+2*m)^2:=by
      nlinarith [Nat.zero_le (n+a+r+2*d+2*m-1)]
    exact (Nat.mul_le_mul_left 2 (A.trans B)).trans_lt hPow
  obtain ⟨k,hk,Z⟩:=local_long_lag_zero222 b n z (a+i) s m hb hn (by omega) hs hPowLag hLag
  have hK:i+k ≤ 2*(p.gcd r)+2*m:=by dsimp[s,d] at *;omega
  exact hNo (i+k) hK (by simpa only[Nat.add_assoc] using Z)


end Rumor186


namespace OMA.R_oeis_a177356_R96
open OMA.S_oeis_a177356 (rumorSeq)

/-- At one arbitrarily late aligned checkpoint, test one digit slice
and only the actual crossing endpoints, not all potential boundary words. -/
private def CrossingOption177 (b L:ℕ):Prop :=
  ∃ h K v:ℕ,0 < h ∧ h≤K ∧ b∣h ∧ L+h+b≤b^(h+1)*K ∧ v < b ∧
    (∀ t∈PrimeImage155.digitSlice159 b h K v,∃ k,rumorSeq b (b^(h+1)*K-h) (b*t) k=0) ∧
    (∀ q<h/b,∀ l≤h-1,
    (PrimeImage155.greedyThreshold180 b h q).1%b^l=b^l-1 →
    (PrimeImage155.greedyThreshold180 b h q).2=PrimeImage155.maximalGap161 b l →
    (l+2≤h-1 → (PrimeImage155.greedyThreshold180 b h q).1%b^(l+2)≠b^(l+2)-1) →
    (∀ t≤h-1,l≤t→t≤l+1→(PrimeImage155.greedyThreshold180 b h q).1%b^t=b^t-1→
      ((t+1)*((PrimeImage155.greedyThreshold180 b h q).1/b^t+1))%b=t-l) →
    ∃ k,rumorSeq b (b^(h+1)*K) (b*(b^h*K-1-PrimeImage155.maximalGap161 b l)) k=0)

private theorem crossing_option_terminate177 (b n z0:ℕ)(hb:1 < b)(hn:0 < n)
    (hOpt:CrossingOption177 b (n+1)):
    ∃ k,rumorSeq b n z0 k=0:=by
  obtain ⟨h,K,v,hh,hK,hd,hLate,hv,hSlice,hCross⟩:=hOpt
  apply PrimeImage155.grid_terminate157 b n z0 h K hb hn hh hK hd (by omega)
  apply PrimeImage155.slice_terminate159 b h K v hb hh hK hv hSlice
  intro y hy _
  classical
  obtain ⟨hGrid,hNot⟩:=Finset.mem_filter.mp hy
  have hDef:0 < PrimeImage155.gridDeficit159 b h K y:=by
    by_contra hZero
    exact hNot (PrimeImage155.saturated_slice159 b h K v y hb hh hK hv hGrid (by omega))
  have H: y∈PrimeImage155.crossingEndpoints177 b h K:=(PrimeImage155.crossing_deficit177 b h K y hb hh hK hd hGrid).mp hDef
  rw[PrimeImage155.threshold_endpoints177 b h K hb hh hd,PrimeImage155.greedy_endpoints180 b h K hb hh hK hd] at H
  obtain ⟨q,hq,hY⟩:=Finset.mem_image.mp H
  have hq':q<h/b:=Finset.mem_range.mp hq
  obtain ⟨_,_,l,hl,hDigits,hGap⟩:=PrimeImage155.greedy_threshold180 b h q hb hh hd hq'
  obtain ⟨k,hZero⟩:=hCross q hq' l hl hDigits hGap (fun hL=>PrimeImage155.greedy_carry_width180 b h q l hb hh hL hGap)
    (fun t ht h1 h2 hR=>PrimeImage155.greedy_carry_congruence180 b h q l t hb hh ht h1 h2 hR hGap)
  rw[←hY,hGap];exact ⟨k,hZero⟩


/-- The aligned base-b layer uses the multiplier R_k+1, where R_k
is the base-b repunit. Instead of near-top crossing endpoints, it
suffices to terminate their exactly reconstructed late-layer states.
The exclusion of b | (l+2) follows from the carry congruence. -/
private def RepunitOption183 (b L:ℕ):Prop :=
  ∃ h w v:ℕ,
    let K:=PrimeImage155.rep183 b w+1
    let N:=b^(h+1)*K
    0 < h ∧ 0 < w ∧ h≤K ∧ b∣h ∧ L+h+b≤N ∧ v < b ∧
    (∀ t∈PrimeImage155.digitSlice159 b h K v,∃ k,rumorSeq b (N-h) (b*t) k=0) ∧
    (∀ q<h/b,∀ l≤h-1,
    (PrimeImage155.greedyThreshold180 b h q).1%b^l=b^l-1 →
    (PrimeImage155.greedyThreshold180 b h q).2=PrimeImage155.maximalGap161 b l →
    (l+2≤h-1 → (PrimeImage155.greedyThreshold180 b h q).1%b^(l+2)≠b^(l+2)-1) →
    (∀ t≤h-1,l≤t→t≤l+1→(PrimeImage155.greedyThreshold180 b h q).1%b^t=b^t-1→
      ((t+1)*((PrimeImage155.greedyThreshold180 b h q).1/b^t+1))%b=t-l) →
    (¬b∣l+2) →
    let T:=h+w-l-1
    ∃ k,rumorSeq b (N+T) (T+b*(b^h-PrimeImage155.rep183 b h)) k=0)

private theorem repunit_option_crossing183 (b L:ℕ)(hb:1 < b)
    (hOpt:RepunitOption183 b L):CrossingOption177 b L:=by
  obtain ⟨h,w,v,hh,hw,hK,hd,hLate,hv,hSlice,hReturn⟩:=hOpt
  refine ⟨h,PrimeImage155.rep183 b w+1,v,hh,hK,hd,hLate,hv,hSlice,?_⟩
  intro q hq l hl hDigits hGap hWidth hCong
  let a:=(PrimeImage155.greedyThreshold180 b h q).1
  have hIndex:=PrimeImage155.carry_index183 b h a l hb hh hd hl hDigits hCong
  obtain ⟨m,hm⟩:=hReturn q hq l hl hDigits hGap hWidth hCong hIndex
  let K:=PrimeImage155.rep183 b w+1
  let N:=b^(h+1)*K
  let T:=h+w-l-1
  let z:=b*(b^h*K-1-PrimeImage155.maximalGap161 b l)
  have E:=PrimeImage155.boundary_return183 b h w l hb hh hw hl
  change rumorSeq b N z T=T+b*(b^h-PrimeImage155.rep183 b h) at E
  have J:=PrimeImage155.shifted155 b N z T m
  rw[E] at J
  exact ⟨T+m,J.symm.trans hm⟩

/-- A finite scaled rational-strip lag certificate can replace
the cofinal checkpoint test. Integer scale Q permits rational slopes. -/
private def StripLagOption203 (b n z:ℕ):Prop :=
  ∃ (a p m:ℕ) (Q L S W:ℤ), 0 < a ∧ 0 < p ∧ 0 < Q ∧
    2*W < Q*(b:ℤ)^m ∧
    (∀ i ≤ m+2*p, L ≤ Q*(rumorSeq b n z (a+i):ℤ)-S*(i:ℤ) ∧
      Q*(rumorSeq b n z (a+i):ℤ)-S*(i:ℤ) ≤ L+W) ∧
    ∀ i < m+p, Rumor186.quotient b n z (a+i+p)=Rumor186.quotient b n z (a+i)

private theorem lag_option_terminate203 (b n z:ℕ)(hb:1 < b)(hn:0 < n)
    (h:StripLagOption203 b n z):∃ k,rumorSeq b n z k=0 := by
  obtain ⟨a,p,m,Q,L,S,W,ha,hp,hQ,hpow,hStrip,hLag⟩:=h
  exact Rumor186.strip_lag_zero b n z a p m Q L S W hb hn ha hp hQ hStrip hpow hLag

/-- A sufficiently long low-jump normalized window is a third
independent certificate, without assuming periodic quotient digits. -/
private def JumpOption222 (b n z : ℕ) : Prop :=
  ∃ a m : ℕ, 0 < a ∧ 2*(n+a+m+2) < b^m ∧
    ∀ i ≤ m+1,
      ((b:ℚ)+1)*|Rumor186.norm222 b n z (a+i+1)-Rumor186.norm222 b n z (a+i)|+
        (b:ℚ)/(n+a+1:ℕ) < 1

private theorem jump_option_terminate222 (b n z : ℕ) (hb : 1 < b) (hn : 0 < n)
    (H : JumpOption222 b n z) : ∃ k, rumorSeq b n z k=0 := by
  obtain ⟨a,m,ha,hpow,hSmall⟩:=H
  exact Rumor186.small_jump_zero222 b n z a m hb hn ha hpow hSmall

/-- A finite real alphabet approached asymptotically is a fourth
independent sufficient certificate. -/
private def FiniteAlphabetOption229 (b n z:ℕ) : Prop :=
  ∃ F:Finset ℝ,(∀ v∈F,0≤v ∧ v≤1) ∧
    ∀ ε:ℝ,0<ε→∃ A:ℕ,∀ i≥A,∃ v∈F,|Rumor186.normR229 b n z i-v|<ε

private theorem finite_option_terminate229 (b n z:ℕ)(hb:1<b)(hn:0<n)
    (h:FiniteAlphabetOption229 b n z):∃ k,rumorSeq b n z k=0:=by
  obtain ⟨F,hF,hNear⟩:=h
  exact Rumor186.eventual_finite_alphabet_zero229 b n z F hb hn hF hNear

/-- Three occurrences with base-smooth offset gcd constitute a fifth
sufficient certificate. Coprime offsets correspond to t=0. -/
private def SmoothRepeatOption232 (b n z:ℕ):Prop :=
  ∃ a p r t m:ℕ,0 < a ∧ 0 < p ∧ p < r ∧ p.gcd r ∣ b^t ∧
    2*(n+a+r+t+m)^2 < b^m ∧
    ∀ i < t+m,Rumor186.quotient b n z (a+p+i)=Rumor186.quotient b n z (a+i) ∧
      Rumor186.quotient b n z (a+r+i)=Rumor186.quotient b n z (a+i)

private theorem repeat_option_terminate232 (b n z:ℕ)(hb:1 < b)(hn:0 < n)
    (H:SmoothRepeatOption232 b n z):∃ k,rumorSeq b n z k=0:=by
  obtain ⟨a,p,r,t,m,ha,hp,hpr,hsmooth,hpow,hrep⟩:=H
  exact ⟨a+t,Rumor186.smooth_repeat_zero232 b n z a p r t m hb hn ha hp hpr hsmooth hpow hrep⟩

private def SmallGcdOption233 (b n z:ℕ):Prop :=
  ∃ a p r m:ℕ,0 < a ∧ 0 < p ∧ p < r ∧
    2*(n+a+r+2*(p.gcd r)+2*m)^2 < b^m ∧
    ∀ i < 2*(p.gcd r)+2*m,
      Rumor186.quotient b n z (a+p+i)=Rumor186.quotient b n z (a+i) ∧
      Rumor186.quotient b n z (a+r+i)=Rumor186.quotient b n z (a+i)

private theorem small_gcd_terminate233 (b n z:ℕ)(hb:1 < b)(hn:0 < n)
    (H:SmallGcdOption233 b n z):∃ k,rumorSeq b n z k=0:=by
  obtain ⟨a,p,r,m,ha,hp,hpr,hpow,hrep⟩:=H
  obtain ⟨k,_,Z⟩:=Rumor186.small_gcd_repeat233 b n z a p r m hb hn ha hp hpr hpow hrep
  exact ⟨a+k,Z⟩

/-- Prime bases: either cofinal aligned checkpoints or an exact finite overlap or low normalized jumps. -/
def H1 : Prop := ∀ b n z:ℕ,b.Prime→0 < n→
  RepunitOption183 b (n+1) ∨ StripLagOption203 b n z ∨ JumpOption222 b n z ∨ FiniteAlphabetOption229 b n z ∨ SmoothRepeatOption232 b n z ∨ SmallGcdOption233 b n z

/-- Composite bases: the same two independent sufficient certificates. -/
def H2 : Prop := ∀ b n z:ℕ,1 < b→¬b.Prime→0 < n→
  RepunitOption183 b (n+1) ∨ StripLagOption203 b n z ∨ JumpOption222 b n z ∨ FiniteAlphabetOption229 b n z ∨ SmoothRepeatOption232 b n z ∨ SmallGcdOption233 b n z

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a177356.main := by
  intro h1 h2 b n z hb hn
  by_cases hp:b.Prime
  · rcases h1 b n z hp hn with H | H | H | H | H | H
    · exact crossing_option_terminate177 b n z hb hn (repunit_option_crossing183 b (n+1) hb H)
    · exact lag_option_terminate203 b n z hb hn H
    · exact jump_option_terminate222 b n z hb hn H
    · exact finite_option_terminate229 b n z hb hn H
    · exact repeat_option_terminate232 b n z hb hn H
    · exact small_gcd_terminate233 b n z hb hn H
  · rcases h2 b n z hb hp hn with H | H | H | H | H | H
    · exact crossing_option_terminate177 b n z hb hn (repunit_option_crossing183 b (n+1) hb H)
    · exact lag_option_terminate203 b n z hb hn H
    · exact jump_option_terminate222 b n z hb hn H
    · exact finite_option_terminate229 b n z hb hn H
    · exact repeat_option_terminate232 b n z hb hn H
    · exact small_gcd_terminate233 b n z hb hn H

end OMA.R_oeis_a177356_R96
