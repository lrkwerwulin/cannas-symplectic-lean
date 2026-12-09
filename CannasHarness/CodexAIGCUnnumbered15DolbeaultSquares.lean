import CannasHarness.CodexAIGCUnnumbered15SmoothDolbeaultPair
import CannasHarness.CodexAIGCUnnumbered15ExteriorIdentities

/-! §15.3, printed p.88 / PDF96:b002–b003. The three Dolbeault
identities from the same-atlas split and the exterior derivative algebra. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Smooth.Ch15DolbeaultSquares

open Ch15GlobalPointwise Ch15CoordinateExtDeriv

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Ch15Chart n) M]
  [IsManifold 𝓘(ℝ, Ch15Chart n) ∞ M]

local notation "C" => Ch15Chart n
local notation "d" => ComplexForm.exteriorDerivative
local notation "CF" => ComplexForm C M

/-- A degree-adjusted smooth split, preserving the literal actual component relations. -/
theorem split_smooth_atDegree (J : AlmostComplexStructure C M) (hJ : SameAtlasCompatible J)
    {k : ℕ} (p q : ℕ) (hk : p+q=k) (A : CF k)
    (hS : ComplexForm.IsSmooth A) (hT : ComplexForm.HasBidegree J p q A) :
    ∃ B D : CF (k+1),
      d A = B+D ∧
      ComplexForm.IsComponent J (d A) ⟨p+1, by omega⟩ B ∧
      ComplexForm.IsComponent J (d A) ⟨p, by omega⟩ D ∧
      ComplexForm.IsSmooth B ∧ ComplexForm.IsSmooth D ∧
      ComplexForm.HasBidegree J (p+1) q B ∧
      ComplexForm.HasBidegree J p (q+1) D := by
  subst k
  obtain ⟨B,D,h,hB,hD⟩ := exteriorDerivative_exists_global_pointwise J hJ p q ⟨A,hS,hT⟩
  let i : Fin ((p+q)+1+1) := ⟨p+1,by omega⟩
  let j : Fin ((p+q)+1+1) := ⟨p,by omega⟩
  have hij : i ≠ j := by
    intro h'
    have hv : p+1=p := congrArg Fin.val h'
    omega
  have hi : (p+q)+1-i.val=q := by change p+q+1-(p+1)=q; omega
  have hj : (p+q)+1-j.val=q+1 := by change p+q+1-p=q+1; omega
  obtain ⟨hBi,hDj,_⟩ := complexForm_twoComponents J i j hij (by rwa [hi]) (by rwa [hj]) h
  have hd := Ch15ChartNaturality.exteriorDerivative_isSmooth A hS
  exact ⟨B,D,h,hBi,hDj,complexForm_isComponent_isSmooth J hJ hd hBi,
    complexForm_isComponent_isSmooth J hJ hd hDj,hB,hD⟩

/-- The arbitrary-degree left component is literally `IsDel` after transport
along the total-degree equality. This handles changing the first index. -/
theorem isDel_transport_iff (J : AlmostComplexStructure C M)
    {k p q : ℕ} (hk : p+q=k) (A : CF k) (B : CF (k+1)) :
    IsDel (r := p) (s := q) J (hk.symm ▸ A)
      ((congrArg (fun m => m+1) hk).symm ▸ B) ↔
      ComplexForm.IsComponent J (d A) ⟨p+1, by omega⟩ B := by
  subst k
  rfl

/-- The arbitrary-degree right component is literally `IsDelBar` after transport. -/
theorem isDelBar_transport_iff (J : AlmostComplexStructure C M)
    {k p q : ℕ} (hk : p+q=k) (A : CF k) (B : CF (k+1)) :
    IsDelBar (r := p) (s := q) J (hk.symm ▸ A)
      ((congrArg (fun m => m+1) hk).symm ▸ B) ↔
      ComplexForm.IsComponent J (d A) ⟨p, by omega⟩ B := by
  subst k
  rfl

private theorem hasBidegree_add (J : AlmostComplexStructure C M)
    {k p q : ℕ} {A B : CF k} (hA : ComplexForm.HasBidegree J p q A)
    (hB : ComplexForm.HasBidegree J p q B) :
    ComplexForm.HasBidegree J p q (A+B) := by
  refine ⟨hA.1, fun x v => ?_⟩
  change (∑ i, (A x + B x) (Function.update v i (J.endomorphism x (v i)))) = _
  simp only [ContinuousAlternatingMap.add_apply, Pi.add_apply, Finset.sum_add_distrib, hA.2 x v,
    hB.2 x v, mul_add]

/-- Independent types force all three terms to vanish if their sum is zero. -/
theorem three_bidegrees_eq_zero (J : AlmostComplexStructure C M) {k : ℕ}
    (i j l : Fin (k+1)) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (A B D : CF k) (hA : ComplexForm.HasBidegree J i.val (k-i.val) A)
    (hB : ComplexForm.HasBidegree J j.val (k-j.val) B)
    (hD : ComplexForm.HasBidegree J l.val (k-l.val) D) (h : A+B+D=0) :
    A=0 ∧ B=0 ∧ D=0 := by
  let f : Fin (k+1) → CF k := fun t => (if t=i then A else 0) +
    (if t=j then B else 0) + (if t=l then D else 0)
  have hi : f i = A := by simp [f, hij, hil]
  have hj : f j = B := by simp [f, Ne.symm hij, hjl]
  have hl : f l = D := by simp [f, Ne.symm hil, Ne.symm hjl]
  have hz (t : Fin (k+1)) : ComplexForm.HasBidegree J t.val (k-t.val) (0 : CF k) :=
    ⟨Nat.add_sub_of_le (Nat.le_of_lt_succ t.isLt), by simp⟩
  have hf (t : Fin (k+1)) : ComplexForm.HasBidegree J t.val (k-t.val) (f t) := by
    rcases eq_or_ne t i with rfl | ht
    · rwa [hi]
    rcases eq_or_ne t j with rfl | hu
    · rwa [hj]
    rcases eq_or_ne t l with rfl | hv
    · rwa [hl]
    simpa [f, ht, hu, hv] using hz t
  have hs : (∑ t, f t) = ∑ _ : Fin (k+1), (0 : CF k) := by
    simpa [f, Finset.sum_add_distrib] using h
  have he := complexForm_bidegreeSum_unique J f (fun _ => 0) hf hz hs
  exact ⟨hi.symm.trans (congrFun he i), hj.symm.trans (congrFun he j),
    hl.symm.trans (congrFun he l)⟩

/-- All three quadratic Dolbeault identities for a smooth pure form. The
second derivative of the left branch is written at its actual component
indices, equivalently `IsDel` / `IsDelBar` by the transport lemmas. -/
theorem dolbeault_square_relations_of_exterior_algebra
    (J : AlmostComplexStructure C M) (hJ : SameAtlasCompatible J)
    (hd2 : ∀ {k : ℕ} (A : CF k), ComplexForm.IsSmooth A → d (d A) = 0)
    (hdadd : ∀ {k : ℕ} (A B : CF k), ComplexForm.IsSmooth A → ComplexForm.IsSmooth B →
      d (A+B) = d A + d B)
    (p q : ℕ) (A : FormsOfBidegree J p q) :
    ∃ B D : CF (p+(q+1)),
      IsDel J A.1 B ∧ IsDelBar J A.1 D ∧ d A.1 = B+D ∧
      ∃ U V : CF (p+(q+2)),
        ComplexForm.IsComponent J (d B) ⟨p+2,by omega⟩ 0 ∧
        ComplexForm.IsComponent J (d B) ⟨p+1,by omega⟩ U ∧
        IsDel (r := p) (s := q+1) J D V ∧ IsDelBar (r := p) (s := q+1) J D 0 ∧
        U+V=0 := by
  obtain ⟨B,D,h,hBi,hDi,hBS,hDS,hBT,hDT⟩ :=
    split_smooth_atDegree J hJ p q rfl A.1 A.2.1 A.2.2
  obtain ⟨L,U,hB,hL,hU,_,_,hLT,hUT⟩ :=
    split_smooth_atDegree J hJ (p+1) q (by omega) B hBS hBT
  obtain ⟨V,R,hD,hV,hR,_,_,hVT,hRT⟩ :=
    split_smooth_atDegree J hJ p (q+1) rfl D hDS hDT
  have hsum : L+(U+V)+R=0 := by
    calc
      L+(U+V)+R = (L+U)+(V+R) := by abel
      _ = d B + d D := congrArg₂ (·+·) hB.symm hD.symm
      _ = d (B+D) := (hdadd B D hBS hDS).symm
      _ = d (d A.1) := congrArg d h.symm
      _ = 0 := hd2 A.1 A.2.1
  let i : Fin (p+(q+2)+1) := ⟨p+2,by omega⟩
  let j : Fin (p+(q+2)+1) := ⟨p+1,by omega⟩
  let l : Fin (p+(q+2)+1) := ⟨p,by omega⟩
  have hij : i ≠ j := by
    intro h'
    have hval : p+2=p+1 := congrArg Fin.val h'
    omega
  have hil : i ≠ l := by
    intro h'
    have hval : p+2=p := congrArg Fin.val h'
    omega
  have hjl : j ≠ l := by
    intro h'
    have hval : p+1=p := congrArg Fin.val h'
    omega
  have hi : p+(q+2)-i.val=q := by change p+(q+2)-(p+2)=q; omega
  have hj : p+(q+2)-j.val=q+1 := by change p+(q+2)-(p+1)=q+1; omega
  have hl : p+(q+2)-l.val=q+2 := by change p+(q+2)-p=q+2; omega
  have hM := hasBidegree_add J hUT hVT
  obtain ⟨hL0,hM0,hR0⟩ :=
    three_bidegrees_eq_zero J i j l hij hil hjl L (U+V) R
      (by rwa [hi]) (by rwa [hj]) (by rwa [hl]) hsum
  exact ⟨B,D,hBi,hDi,h,U,V,hL0 ▸ hL,hU,hV,hR0 ▸ hR,hM0⟩

/-- The book's named square-zero statement, without any converse
integrability claim. -/
theorem delBarSquaresToZero_of_exterior_algebra
    (J : AlmostComplexStructure C M) (hJ : SameAtlasCompatible J)
    (hd2 : ∀ {k : ℕ} (A : CF k), ComplexForm.IsSmooth A → d (d A) = 0)
    (hdadd : ∀ {k : ℕ} (A B : CF k), ComplexForm.IsSmooth A → ComplexForm.IsSmooth B →
      d (A+B) = d A + d B) :
    DelBarSquaresToZero J := by
  intro p q A
  obtain ⟨_,D,_,hD,_,_,_,_,_,_,hR,_⟩ :=
    dolbeault_square_relations_of_exterior_algebra J hJ hd2 hdadd p q A
  exact ⟨D,hD,hR⟩

/-- The actual Dolbeault relations for any chosen first components.
No exterior derivative identities are assumptions: those come from
the genuine chart-natural exterior derivative. -/
theorem dolbeault_square_relations_of_sameAtlasCompatible
    (J : AlmostComplexStructure C M) (hJ : SameAtlasCompatible J)
    (p q : ℕ) (A : FormsOfBidegree J p q)
    (B D : CF (p+(q+1))) (hBi : IsDel J A.1 B) (hDi : IsDelBar J A.1 D) :
    ∃ U V : CF (p+(q+2)),
      ComplexForm.IsComponent J (d B) ⟨p+2,by omega⟩ 0 ∧
      ComplexForm.IsComponent J (d B) ⟨p+1,by omega⟩ U ∧
      IsDel (r := p) (s := q+1) J D V ∧ IsDelBar (r := p) (s := q+1) J D 0 ∧
      U+V=0 := by
  obtain ⟨B',D',hB',hD',_,h⟩ :=
    dolbeault_square_relations_of_exterior_algebra J hJ
      Ch15ChartNaturality.exteriorDerivative_sq Ch15ChartNaturality.exteriorDerivative_add p q A
  rw [complexForm_isComponent_unique J hBi hB', complexForm_isComponent_unique J hDi hD']
  exact h

/-- The literal named §15.3 square-zero claim follows from chart
compatibility alone, with the actual exterior derivative. -/
theorem delBarSquaresToZero_of_sameAtlasCompatible
    (J : AlmostComplexStructure C M) (hJ : SameAtlasCompatible J) : DelBarSquaresToZero J :=
  delBarSquaresToZero_of_exterior_algebra J hJ
    Ch15ChartNaturality.exteriorDerivative_sq Ch15ChartNaturality.exteriorDerivative_add

#print axioms dolbeault_square_relations_of_sameAtlasCompatible
#print axioms delBarSquaresToZero_of_sameAtlasCompatible
#print axioms split_smooth_atDegree
#print axioms isDel_transport_iff
#print axioms isDelBar_transport_iff
#print axioms three_bidegrees_eq_zero
#print axioms dolbeault_square_relations_of_exterior_algebra
#print axioms delBarSquaresToZero_of_exterior_algebra

end CannasHarness.Smooth.Ch15DolbeaultSquares
