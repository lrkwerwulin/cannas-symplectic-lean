import CannasHarness.Chapter24ActualSO3NativeShiftGaugeDiffeomorph

/-! Cannas da Silva §24.4 (printed p. 150, PDF p. 158:b002).
The actual smooth SO(3) orbit quotient of the original signed shifted zero level.
This module does not descend the symplectic form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeShiftSmoothQuotient

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3NativeShiftFree
  Chapter24ActualSO3NativeShiftGaugeFrame Chapter24ActualSO3NativeShiftGaugeCoordinates
  Chapter24ActualSO3NativeShiftGaugeSection Chapter24ActualSO3NativeShiftGaugeOrbitTopology
  Chapter24ActualSO3NativeShiftGaugeLocalSmooth Chapter24ActualSO3NativeShiftGaugeProduct
  Chapter24ActualSO3NativeShiftGaugeReconstructionSmooth Chapter24ActualSO3NativeShiftLevelAtlas
  Chapter24ActualSO3NativeShiftGaugeDiffeomorph

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

variable {x : Position} {hx : x ≠ 0}
local notation "IG" => (𝓘(ℝ,Skew))
local notation "IQ" => (𝓘(ℝ,ℝ × ℝ))
local notation "IGQ" => (ModelWithCorners.prod IG IQ)
local notation "IL" => (𝓘(ℝ,ActualShiftLevelModel))

/-- The literal positive half-plane of radius and radial covector. -/
def actualShiftQuotientPlane : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨actualShiftGaugePositivePlane,actualShiftGaugePositivePlane_open⟩

/-- Rebracket the existing radial pair into the actual open half-plane. -/
def actualShiftRadialPairOpenHomeomorph : ActualShiftRadialPair ≃ₜ actualShiftQuotientPlane where
  toFun t := ⟨(t.1.val,t.2),t.1.property⟩
  invFun t := (⟨t.val.1,t.property⟩,t.val.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (((continuous_subtype_val : Continuous (Subtype.val : GaugeRadialBase → ℝ)).comp
      continuous_fst).prodMk continuous_snd).subtype_mk _
  continuous_invFun :=
    (((continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)).comp continuous_subtype_val).subtype_mk
      _).prodMk (continuous_snd.comp continuous_subtype_val)

/-- The source is literally the inherited quotient topology, not a new topology. -/
def actualShiftQuotientOpenHomeomorph (hx : x ≠ 0) :
    ActualShiftGaugeOrbitQuotient x ≃ₜ actualShiftQuotientPlane :=
  (actualShiftGaugeOrbitHomeomorph hx).trans actualShiftRadialPairOpenHomeomorph

def actualShiftQuotientCoordinates (hx : x ≠ 0) :
    ActualShiftGaugeOrbitQuotient x → ℝ × ℝ :=
  Subtype.val ∘ actualShiftQuotientOpenHomeomorph hx

theorem actualShiftQuotientCoordinates_openEmbedding (hx : x ≠ 0) :
    Topology.IsOpenEmbedding (actualShiftQuotientCoordinates hx) :=
  actualShiftQuotientPlane.isOpenEmbedding'.comp (actualShiftQuotientOpenHomeomorph hx).isOpenEmbedding

private theorem actualShiftQuotientNonempty (hx : x ≠ 0) :
    Nonempty (ActualShiftGaugeOrbitQuotient x) :=
  ⟨Quotient.mk'' (actualShiftGaugeSection hx ⟨1,zero_lt_one⟩ 0)⟩

/-- Single global chart on the set of original SO(3) orbits,
and with precisely the original quotient topology. -/
@[reducible] def actualShiftQuotientChartedSpace (hx : x ≠ 0) :
    ChartedSpace (ℝ × ℝ) (ActualShiftGaugeOrbitQuotient x) :=
  letI := actualShiftQuotientNonempty hx
  (actualShiftQuotientCoordinates_openEmbedding hx).singletonChartedSpace

theorem actualShiftQuotient_isManifold (hx : x ≠ 0) :
    letI := actualShiftQuotientChartedSpace hx
    IsManifold IQ ∞ (ActualShiftGaugeOrbitQuotient x) := by
  letI := actualShiftQuotientNonempty hx
  exact (actualShiftQuotientCoordinates_openEmbedding hx).isManifold_singleton

def actualShiftQuotientProjection (x : Position) :
    ActualShiftedZero x → ActualShiftGaugeOrbitQuotient x :=
  Quotient.mk''

theorem actualShiftQuotientCoordinates_range (hx : x ≠ 0) :
    range (actualShiftQuotientCoordinates hx) = (actualShiftQuotientPlane : Set (ℝ × ℝ)) := by
  ext b
  constructor
  · rintro ⟨q,rfl⟩
    exact (actualShiftQuotientOpenHomeomorph hx q).property
  · intro hb
    exact ⟨(actualShiftQuotientOpenHomeomorph hx).symm ⟨b,hb⟩,
      congrArg Subtype.val ((actualShiftQuotientOpenHomeomorph hx).apply_symm_apply ⟨b,hb⟩)⟩

theorem actualShiftQuotient_chartAt (hx : x ≠ 0) (q : ActualShiftGaugeOrbitQuotient x) :
    letI := actualShiftQuotientChartedSpace hx
    let C := chartAt (ℝ × ℝ) q
    C.source = univ ∧ C.target = (actualShiftQuotientPlane : Set (ℝ × ℝ)) ∧
      (C : ActualShiftGaugeOrbitQuotient x → ℝ × ℝ) = actualShiftQuotientCoordinates hx := by
  letI := actualShiftQuotientNonempty hx
  let e := actualShiftQuotientCoordinates_openEmbedding hx
  change (e.toOpenPartialHomeomorph _).source = univ ∧
    (e.toOpenPartialHomeomorph _).target = _ ∧ _ = _
  exact ⟨e.toOpenPartialHomeomorph_source _, (e.toOpenPartialHomeomorph_target _).trans
    (actualShiftQuotientCoordinates_range hx),rfl⟩

theorem actualShiftQuotientProjection_coordinates (hx : x ≠ 0) (z : ActualShiftedZero x) :
    actualShiftQuotientCoordinates hx (actualShiftQuotientProjection x z) =
      (actualShiftGaugeRadius z,actualShiftGaugeRadialCovector z) :=
  rfl

theorem actualShiftQuotientProjection_smooth (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualShiftLevelChartedSpace A
    letI := actualShiftQuotientChartedSpace hx
    ContMDiff IL IQ ∞ (actualShiftQuotientProjection x) := by
  letI := actualShiftLevelChartedSpace A
  letI := actualShiftQuotientNonempty hx
  have h : ContMDiff IL IQ ∞
      (actualShiftQuotientCoordinates hx ∘ actualShiftQuotientProjection x) := by
    change ContMDiff IL IQ ∞ (Prod.snd ∘ actualShiftGaugeAmbientCoordinates hx)
    exact contMDiff_snd.comp (actualShiftGaugeAmbientCoordinates_smooth A)
  exact h.of_comp_isOpenEmbedding (actualShiftQuotientCoordinates_openEmbedding hx)

/-- Physically fix the absolute rotation frame while leaving true r,s unchanged. -/
def actualShiftQuotientParamAtFrame (hx : x ≠ 0) (g : Chapter22ActualSO3GramIdentityChart.SO3)
    (q : ActualShiftGaugeOrbitQuotient x) : actualShiftGaugePositiveParams :=
  ⟨(g,actualShiftQuotientCoordinates hx q),(actualShiftQuotientOpenHomeomorph hx q).property⟩

/-- Actual right inverse of the quotient projection obtained by physical reconstruction. -/
def actualShiftQuotientSectionAtFrame (hx : x ≠ 0) (g : Chapter22ActualSO3GramIdentityChart.SO3) :
    ActualShiftGaugeOrbitQuotient x → ActualShiftedZero x :=
  (actualShiftGaugeOpenEquiv hx).symm ∘ actualShiftQuotientParamAtFrame hx g

theorem actualShiftQuotientSectionAtFrame_smooth
    (A : NativeSO3CoadjointSpherePatch x hx) (g : Chapter22ActualSO3GramIdentityChart.SO3) :
    letI := actualShiftLevelChartedSpace A
    letI := actualShiftQuotientChartedSpace hx
    ContMDiff IQ IL ∞ (actualShiftQuotientSectionAtFrame hx g) := by
  letI := actualShiftLevelChartedSpace A
  letI := actualShiftQuotientChartedSpace hx
  letI := actualShiftQuotientNonempty hx
  have hQ : ContMDiff IQ IQ ∞ (actualShiftQuotientCoordinates hx) :=
    contMDiff_isOpenEmbedding (actualShiftQuotientCoordinates_openEmbedding hx)
  have hG : ContMDiff IQ IG ∞ (fun _ : ActualShiftGaugeOrbitQuotient x => g) :=
    contMDiff_const
  have hp : ContMDiff IQ IGQ ∞ (actualShiftQuotientParamAtFrame hx g) :=
    (ContMDiff.subtypeVal_comp_iff _ _).mp (hG.prodMk hQ)
  exact (actualShiftGaugeOpenEquiv_inverse_smooth A).comp hp

theorem actualShiftQuotientSectionAtFrame_rightInverse (hx : x ≠ 0) (g : Chapter22ActualSO3GramIdentityChart.SO3) :
    RightInverse (actualShiftQuotientSectionAtFrame hx g) (actualShiftQuotientProjection x) := by
  intro q
  apply (actualShiftQuotientCoordinates_openEmbedding hx).injective
  let p := actualShiftQuotientParamAtFrame hx g q
  have hv := congrArg (fun t : actualShiftGaugePositiveParams => t.val.2)
    ((actualShiftGaugeOpenEquiv hx).apply_symm_apply p)
  change (actualShiftGaugeRadius ((actualShiftGaugeOpenEquiv hx).symm p),
    actualShiftGaugeRadialCovector ((actualShiftGaugeOpenEquiv hx).symm p)) =
    actualShiftQuotientCoordinates hx q at hv
  exact hv

/-- Through every point of the true level there is a genuine smooth section
of the quotient projection, not just at the one chosen fixed frame. -/
theorem actualShiftQuotientSectionAtFrame_through (hx : x ≠ 0) (z : ActualShiftedZero x) :
    actualShiftQuotientSectionAtFrame hx (actualShiftGaugeFrame hx z)
      (actualShiftQuotientProjection x z) = z := by
  have hp : actualShiftQuotientParamAtFrame hx (actualShiftGaugeFrame hx z)
      (actualShiftQuotientProjection x z) = actualShiftGaugeOpenEquiv hx z := Subtype.ext rfl
  change (actualShiftGaugeOpenEquiv hx).symm
    (actualShiftQuotientParamAtFrame hx (actualShiftGaugeFrame hx z)
      (actualShiftQuotientProjection x z)) = z
  rw [hp,Equiv.symm_apply_apply]

/-- At the actual fixed absolute frame, the smooth lift is exactly the
earlier physical representative section, not an arbitrary lift. -/
theorem actualShiftQuotientSection_fixed (hx : x ≠ 0) (q : ActualShiftGaugeOrbitQuotient x) :
    actualShiftQuotientSectionAtFrame hx (actualShiftGaugeFixedFrame hx) q =
      actualShiftGaugeSection hx (actualShiftGaugeOrbitHomeomorph hx q).1
        (actualShiftGaugeOrbitHomeomorph hx q).2 := by
  let r := actualShiftGaugeOrbitHomeomorph hx q
  let z := actualShiftGaugeSection hx r.1 r.2
  have hb : actualShiftGaugeCoordinates hx z = r := actualShiftGaugeCoordinates_section hx r
  have hf : actualShiftGaugeFrame hx z = actualShiftGaugeFixedFrame hx :=
    actualShiftGaugeSection_fixedFrame hx r.1 r.2
  apply (actualShiftGaugeOpenEquiv hx).injective
  change (actualShiftGaugeOpenEquiv hx) ((actualShiftGaugeOpenEquiv hx).symm
    (actualShiftQuotientParamAtFrame hx (actualShiftGaugeFixedFrame hx) q)) =
      actualShiftGaugeOpenEquiv hx z
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  change (actualShiftGaugeFixedFrame hx,(r.1.val,r.2)) =
    (actualShiftGaugeFrame hx z,((actualShiftGaugeCoordinates hx z).1.val,
      (actualShiftGaugeCoordinates hx z).2))
  rw [hf,hb]

/-- The intrinsic differential of the original quotient map is split onto
at every point, with the actual same-frame section furnishing the right inverse. -/
theorem actualShiftQuotientProjection_mfderiv_rightInverse
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftedZero x) :
    letI := actualShiftLevelChartedSpace A
    letI := actualShiftQuotientChartedSpace hx
    RightInverse
      (mfderiv IQ IL (actualShiftQuotientSectionAtFrame hx (actualShiftGaugeFrame hx z))
        (actualShiftQuotientProjection x z))
      (mfderiv IL IQ (actualShiftQuotientProjection x) z) := by
  letI := actualShiftLevelChartedSpace A
  letI := actualShiftQuotientChartedSpace hx
  let P := actualShiftQuotientProjection x
  let S := actualShiftQuotientSectionAtFrame hx (actualShiftGaugeFrame hx z)
  have hS : MDifferentiableAt IQ IL S (P z) :=
    (actualShiftQuotientSectionAtFrame_smooth A (actualShiftGaugeFrame hx z)).mdifferentiableAt
      (by simp)
  have hP : MDifferentiableAt IL IQ P z :=
    (actualShiftQuotientProjection_smooth A).mdifferentiableAt (by simp)
  have hbase : S (P z) = z := actualShiftQuotientSectionAtFrame_through hx z
  have hId : P ∘ S = id :=
    funext (actualShiftQuotientSectionAtFrame_rightInverse hx (actualShiftGaugeFrame hx z))
  have hD := mfderiv_comp_of_eq hP hS hbase
  rw [hId,mfderiv_id,hbase] at hD
  intro v
  exact congrArg (fun T : _ →L[ℝ] _ => T v) hD.symm

theorem actualShiftQuotientProjection_mfderiv_surjective
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftedZero x) :
    letI := actualShiftLevelChartedSpace A
    letI := actualShiftQuotientChartedSpace hx
    Surjective (mfderiv IL IQ (actualShiftQuotientProjection x) z) :=
  (actualShiftQuotientProjection_mfderiv_rightInverse A z).surjective

#print axioms actualShiftQuotient_chartAt
#print axioms actualShiftQuotientProjection_coordinates
#print axioms actualShiftQuotientProjection_smooth
#print axioms actualShiftQuotientSectionAtFrame_smooth
#print axioms actualShiftQuotientSectionAtFrame_rightInverse
#print axioms actualShiftQuotientSectionAtFrame_through
#print axioms actualShiftQuotientSection_fixed
#print axioms actualShiftQuotientProjection_mfderiv_rightInverse
#print axioms actualShiftQuotientProjection_mfderiv_surjective

end CannasHarness.Chapter24ActualSO3NativeShiftSmoothQuotient
