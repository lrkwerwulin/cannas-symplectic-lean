import CannasHarness.Chapter24ActualSO3NativeFixedCoadjointLevel
import CannasHarness.Chapter24ActualSO3AngularVectorRegular
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Cannas da Silva §24.4 (printed p. 150, PDF p. 158:b002).
The literal nonzero fixed angular level has a genuine local normal form in
the original native cotangent coordinates, from the actual full-rank derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeFixedRegularChart

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CoadjointAngular
  Chapter22ActualSO3NativeAngular Chapter22ActualSO3AxialRiesz
  Chapter24ActualSO3CoadjointShiftRank Chapter24ActualSO3AngularVectorRegular
  Chapter24ActualSO3NativeFixedCoadjointLevel

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

local notation "IW" => (𝓘(ℝ,W))
local notation "IP" => (𝓘(ℝ,Position))
local notation "IC" => (ModelWithCorners.prod IP (𝓘(ℝ,Cov)))

variable {x : Position}

/-- Literal same angular fiber in the calibrated axial coordinates. -/
theorem actualSO3NativeFixedMoment_iff (q : NativeCotangent) (x : Position) :
    actualSO3AngularDual q = actualSO3NativeFixedValue x ↔
      actualNativeAngularMomentum q = x := by
  rw [actualAngularDual_in_axial_Riesz]
  exact actualDualAxialIdentification.injective.eq_iff

theorem actualSO3NativeFixedAxialDerivative_surjective (hx : x ≠ 0)
    (p : ActualSO3NativeFixedLevel x) :
    Surjective (actualAngularAxialDifferential p.val) := by
  apply actualAngularAxialDifferential_surjective
  rw [(actualSO3NativeFixedMoment_iff p.val x).mp p.property]
  exact hx

abbrev ActualSO3NativeFixedKer (p : ActualSO3NativeFixedLevel x) :=
  (actualAngularAxialDifferential p.val).ker

abbrev ActualSO3NativeFixedNormalModel (p : ActualSO3NativeFixedLevel x) :=
  Position × ActualSO3NativeFixedKer p

local instance kernelNormedGroup (p : ActualSO3NativeFixedLevel x) :
    NormedAddCommGroup (ActualSO3NativeFixedKer p) :=
  Submodule.normedAddCommGroup (actualAngularAxialDifferential p.val).ker

local instance kernelNormedSpace (p : ActualSO3NativeFixedLevel x) :
    NormedSpace ℝ (ActualSO3NativeFixedKer p) :=
  Submodule.normedSpace (actualAngularAxialDifferential p.val).ker

local instance normalNormedSpace (p : ActualSO3NativeFixedLevel x) :
    NormedSpace ℝ (ActualSO3NativeFixedNormalModel p) := Prod.normedSpace

private theorem finite_native_split
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (D : E →L[ℝ] F) (hD : Surjective D) :
    ∃ L : E ≃L[ℝ] (F × D.ker), ∀ v, (L v).1 = D v := by
  have hrange : D.range = ⊤ := LinearMap.range_eq_top_of_surjective _ hD
  obtain ⟨R,hR₀⟩ := D.exists_rightInverse_of_surjective hrange
  have hR (u : F) : D (R u) = u :=
    congrArg (fun T : F →L[ℝ] F => T u) hR₀
  let S := ContinuousLinearMap.id ℝ E - R.comp D
  have hS (v : E) : S v ∈ D.ker := by
    change D (v - R (D v)) = 0
    rw [map_sub,hR,sub_self]
  let P : E →L[ℝ] D.ker := S.codRestrict D.ker hS
  have hP (v : E) : (P v : E) = v - R (D v) := rfl
  let J : E →L[ℝ] (F × D.ker) := D.prod P
  have hJ : Bijective J.toLinearMap := by
    constructor
    · intro a b h
      have h₁ : D a = D b := congrArg Prod.fst h
      have h₂ : (P a : E) = (P b : E) := congrArg (fun w : F × D.ker => w.2.val) h
      rw [hP,hP,h₁] at h₂
      have h₃ := congrArg (fun v : E => v + R (D b)) h₂
      simpa only [sub_add_cancel] using h₃
    · rintro ⟨y,k⟩
      let v := R y + k.val
      have hk : D k.val = 0 := k.property
      have h₁ : D v = y := by
        change D (R y + k.val) = y
        rw [map_add,hR,hk,add_zero]
      refine ⟨v,Prod.ext h₁ (Subtype.ext ?_)⟩
      change (P v : E) = k.val
      rw [hP,h₁]
      change R y + k.val - R y = k.val
      abel
  exact ⟨(LinearEquiv.ofBijective J.toLinearMap hJ).toContinuousLinearEquiv,fun _ => rfl⟩

def actualSO3NativeFixedNormalSplit (hx : x ≠ 0) (p : ActualSO3NativeFixedLevel x) :
    W ≃L[ℝ] ActualSO3NativeFixedNormalModel p :=
  Classical.choose (finite_native_split (actualAngularAxialDifferential p.val)
    (actualSO3NativeFixedAxialDerivative_surjective hx p))

theorem actualSO3NativeFixedNormalSplit_axial (hx : x ≠ 0)
    (p : ActualSO3NativeFixedLevel x) (v : W) :
    (actualSO3NativeFixedNormalSplit hx p v).1 = actualAngularAxialDifferential p.val v :=
  Classical.choose_spec (finite_native_split (actualAngularAxialDifferential p.val)
    (actualSO3NativeFixedAxialDerivative_surjective hx p)) v

theorem actualSO3NativeFixedAxial_smooth :
    ContMDiff IC IP ∞ actualNativeAngularMomentum := by
  let R := actualDualAxialIdentification.symm.toContinuousLinearMap
  have he : actualNativeAngularMomentum = R ∘ actualSO3AngularDual := by
    funext q
    change actualNativeAngularMomentum q =
      actualDualAxialIdentification.symm (actualSO3AngularDual q)
    rw [actualAngularDual_in_axial_Riesz,actualDualAxialIdentification.symm_apply_apply]
  rw [he]
  exact R.contDiff.contMDiff.comp Chapter24ActualSO3CoadjointShiftRank.actualSO3AngularDual_smooth

private theorem originalPack_derivative (w : W) :
    mfderiv IW IC cotPack w = ContinuousLinearMap.id ℝ W := by
  have h := mfderivWithin_range_extChartAt_symm (I := IC) (x := cotPack w)
  rw [ModelWithCorners.range_eq_univ IC,mfderivWithin_univ,preferredNativeCotangentChart_inverse,
    cotangent_extChart_coordinates,cotCoords_pack] at h
  exact h

private theorem actualSO3NativeFixedAxial_chartDerivative (q : NativeCotangent) :
    HasFDerivAt (fun w : W => actualNativeAngularMomentum (cotPack w))
      (actualAngularAxialDifferential q) (cotCoords q) := by
  let f := actualNativeAngularMomentum
  let w := cotCoords q
  have H₁ : MDifferentiableAt IW IC cotPack w := cotPack_smooth.mdifferentiableAt (by simp)
  have H₂ : MDifferentiableAt IC IP f (cotPack w) :=
    actualSO3NativeFixedAxial_smooth.mdifferentiableAt (by simp)
  have H := mfderiv_comp (I := IW) (I' := IC) (I'' := IP) (f := cotPack) (g := f) w H₂ H₁
  rw [originalPack_derivative] at H
  have hq : cotPack w = q := cotPack_coords q
  rw [hq] at H
  change mfderiv IW IP (f ∘ cotPack) w =
    (actualAngularAxialDifferential q).comp (ContinuousLinearMap.id ℝ W) at H
  rw [ContinuousLinearMap.comp_id] at H
  have hBase : HasMFDerivAt IW IP (f ∘ cotPack) w (actualAngularAxialDifferential q) := by
    rw [← H]
    exact (H₂.comp w H₁).hasMFDerivAt
  exact hBase.hasFDerivAt

/-- Native split coordinate on original cotangent W. The first component is
the whole original angular moment difference in three true real components. -/
def actualSO3NativeFixedNormalCoordinates (hx : x ≠ 0) (p : ActualSO3NativeFixedLevel x)
    (w : W) : ActualSO3NativeFixedNormalModel p :=
  (actualNativeAngularMomentum (cotPack w) - x,
    (actualSO3NativeFixedNormalSplit hx p (w - cotCoords p.val)).2)

theorem actualSO3NativeFixedNormalCoordinates_center (hx : x ≠ 0)
    (p : ActualSO3NativeFixedLevel x) :
    actualSO3NativeFixedNormalCoordinates hx p (cotCoords p.val) = 0 := by
  unfold actualSO3NativeFixedNormalCoordinates
  rw [cotPack_coords,(actualSO3NativeFixedMoment_iff p.val x).mp p.property,sub_self,sub_self,map_zero]
  rfl

theorem actualSO3NativeFixedNormalCoordinates_smooth (hx : x ≠ 0)
    (p : ActualSO3NativeFixedLevel x) :
    ContDiff ℝ ∞ (actualSO3NativeFixedNormalCoordinates hx p) := by
  let L := actualSO3NativeFixedNormalSplit hx p
  let P : W →L[ℝ] ActualSO3NativeFixedKer p :=
    (ContinuousLinearMap.snd ℝ Position (ActualSO3NativeFixedKer p)).comp L.toContinuousLinearMap
  have h₁ : ContDiff ℝ ∞ (actualNativeAngularMomentum ∘ cotPack) :=
    (actualSO3NativeFixedAxial_smooth.comp cotPack_smooth).contDiff
  have h₂ : ContDiff ℝ ∞ (fun w : W => w - cotCoords p.val) :=
    contDiff_id.sub contDiff_const
  have hP : ContDiff ℝ ∞ (P : W → ActualSO3NativeFixedKer p) := P.contDiff
  exact (h₁.sub contDiff_const).prodMk (hP.comp h₂)

theorem actualSO3NativeFixedNormalCoordinates_derivative (hx : x ≠ 0)
    (p : ActualSO3NativeFixedLevel x) :
    HasFDerivAt (actualSO3NativeFixedNormalCoordinates hx p)
      (actualSO3NativeFixedNormalSplit hx p).toContinuousLinearMap (cotCoords p.val) := by
  let L := actualSO3NativeFixedNormalSplit hx p
  let w₀ := cotCoords p.val
  let P : W →L[ℝ] ActualSO3NativeFixedKer p :=
    (ContinuousLinearMap.snd ℝ Position (ActualSO3NativeFixedKer p)).comp L.toContinuousLinearMap
  have h₁ : HasFDerivAt (fun w : W => actualNativeAngularMomentum (cotPack w) - x)
      (actualAngularAxialDifferential p.val) w₀ :=
    (actualSO3NativeFixedAxial_chartDerivative p.val).sub_const _
  have hT : HasFDerivAt (fun w : W => w - w₀) (ContinuousLinearMap.id ℝ W) w₀ :=
    (hasFDerivAt_id w₀).sub_const w₀
  have h₂ : HasFDerivAt (fun w : W => P (w-w₀)) P w₀ := by
    have hp := P.hasFDerivAt.comp w₀ hT
    rw [ContinuousLinearMap.comp_id] at hp
    exact hp
  have he : ((actualAngularAxialDifferential p.val).prod P) = L.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    exact Prod.ext (actualSO3NativeFixedNormalSplit_axial hx p v).symm rfl
  have h := h₁.prodMk h₂
  rw [he] at h
  exact h

/-- This chart is on the actual cotangent coordinate model, not defined by
restricting the previously accepted smooth quotient chart. -/
structure ActualSO3NativeFixedRegularChart (hx : x ≠ 0)
    (p : ActualSO3NativeFixedLevel x) where
  chart : OpenPartialHomeomorph W (ActualSO3NativeFixedNormalModel p)
  center_source : cotCoords p.val ∈ chart.source
  center_image : chart (cotCoords p.val) = 0
  formula : (chart : W → ActualSO3NativeFixedNormalModel p) = actualSO3NativeFixedNormalCoordinates hx p
  inverse_smooth : ContDiffOn ℝ ∞ (chart.symm : ActualSO3NativeFixedNormalModel p → W) chart.target

private theorem local_fixed_split_ift
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (z : E) (L : E ≃L[ℝ] F) (hf : ContDiff ℝ ∞ f)
    (hd : HasFDerivAt f L.toContinuousLinearMap z) (hc : f z = 0) :
    ∃ M : OpenPartialHomeomorph E F, z ∈ M.source ∧ M z = 0 ∧
      (M : E → F) = f ∧ ContDiffOn ℝ ∞ (M.symm : F → E) M.target := by
  have ha : ContDiffAt ℝ ∞ f z := hf.contDiffAt
  let N := ha.toOpenPartialHomeomorph f hd (by simp)
  have hN : (N : E → F) = f := rfl
  have hz : z ∈ N.source := ha.mem_toOpenPartialHomeomorph_source hd (by simp)
  let Iso : Set (E →L[ℝ] F) := range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F)
  have hOpen : IsOpen Iso := ContinuousLinearEquiv.isOpen
  let S := fderiv ℝ f ⁻¹' Iso
  have hS : IsOpen S := hOpen.preimage (hf.continuous_fderiv (by simp))
  let M := N.restrOpen S hS
  refine ⟨M,⟨hz,⟨L,hd.fderiv.symm⟩⟩,hc,rfl,?_⟩
  intro u hu
  have hSu : M.symm u ∈ S := (M.map_target hu).2
  obtain ⟨e,he⟩ := hSu
  have hC : ContDiffAt ℝ ∞ f (M.symm u) := hf.contDiffAt
  have hdE : HasFDerivAt f e.toContinuousLinearMap (M.symm u) := by
    rw [he]
    exact (hC.differentiableAt (by simp)).hasFDerivAt
  exact (N.contDiffAt_symm (f₀' := e) hu.1 (by rwa [hN]) (by rwa [hN]) :
    ContDiffAt ℝ ∞ (M.symm : F → E) u).contDiffWithinAt

theorem actualSO3NativeFixedRegularChart_exists (hx : x ≠ 0) (p : ActualSO3NativeFixedLevel x) :
    Nonempty (ActualSO3NativeFixedRegularChart hx p) := by
  obtain ⟨M,hs,hc,hf,hi⟩ := local_fixed_split_ift (actualSO3NativeFixedNormalCoordinates hx p)
    (cotCoords p.val) (actualSO3NativeFixedNormalSplit hx p)
    (actualSO3NativeFixedNormalCoordinates_smooth hx p)
    (actualSO3NativeFixedNormalCoordinates_derivative hx p)
    (actualSO3NativeFixedNormalCoordinates_center hx p)
  exact ⟨⟨M,hs,hc,hf,hi⟩⟩

theorem actualSO3NativeFixedRegularChart_moment_iff (hx : x ≠ 0)
    (p : ActualSO3NativeFixedLevel x) (B : ActualSO3NativeFixedRegularChart hx p) (w : W) :
    actualSO3AngularDual (cotPack w) = actualSO3NativeFixedValue x ↔ (B.chart w).1 = 0 := by
  have h : B.chart w = actualSO3NativeFixedNormalCoordinates hx p w := congrFun B.formula w
  rw [h,actualSO3NativeFixedMoment_iff]
  change actualNativeAngularMomentum (cotPack w) = x ↔ actualNativeAngularMomentum (cotPack w) - x = 0
  exact sub_eq_zero.symm

#print axioms actualSO3NativeFixedMoment_iff
#print axioms actualSO3NativeFixedAxialDerivative_surjective
#print axioms actualSO3NativeFixedNormalSplit_axial
#print axioms actualSO3NativeFixedNormalCoordinates_derivative
#print axioms actualSO3NativeFixedRegularChart_exists
#print axioms actualSO3NativeFixedRegularChart_moment_iff

end CannasHarness.Chapter24ActualSO3NativeFixedRegularChart
