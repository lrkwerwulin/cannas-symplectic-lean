import CannasHarness.Chapter25ActualHopfNativeSmoothHorizontal

/-! Original §25.3 affine-translation direction on the exact round
Hopf bundle, the actual abelian case used in §25.5. An arbitrary
native smooth base covector field gives a genuinely smooth normalized
invariant connection via α + t π*η, with explicit horizontal shift.
No topology or manifold structure on a connection space is installed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 480000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeAffineConnection
open Set Function
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeSubmersion
open CannasHarness.Chapter25ActualHopfNativeVerticalKernel
open CannasHarness.Chapter25ActualHopfNativeConnectionSplit
open CannasHarness.Chapter25ActualHopfNativeSmoothHorizontal
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] hopfS3ChartedSpace hopfS3_real_isManifold
  bookRoundSphereChartedSpace bookRoundSphere_real_isManifold
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "ITB" => ModelWithCorners.tangent IT
local notation "IBB" => ModelWithCorners.tangent IB
local notation "TB" => TangentBundle IT HopfS3
local notation "BB" => TangentBundle IB HopfS2

abbrev ActualHopfBaseCovector := (b : HopfS2) → TangentSpace IB b →L[ℝ] ℝ

/-- An actual finite-dimensional bundle field, applied at the actual
base point and native differential of π. -/
def actualHopfPullbackBaseCovector (η : ActualHopfBaseCovector) (z : HopfS3) :
    TangentSpace IT z →L[ℝ] ℝ :=
  (η (actualHopfRound z)).comp (mfderiv IT IB actualHopfRound z)

def actualHopfAffineConnection (η : ActualHopfBaseCovector) (t : ℝ) (z : HopfS3) :
    TangentSpace IT z →L[ℝ] ℝ :=
  actualHopfConnection z + t • actualHopfPullbackBaseCovector η z

theorem actualHopfAffineConnection_apply (η : ActualHopfBaseCovector) (t : ℝ) (z : HopfS3)
    (v : TangentSpace IT z) :
    actualHopfAffineConnection η t z v = actualHopfConnection z v +
      t * η (actualHopfRound z) (mfderiv IT IB actualHopfRound z v) := rfl

theorem actualHopfAffineConnection_eval_contMDiff (η : ActualHopfBaseCovector)
    (hη : ContMDiff IBB IR ∞ (fun p : BB => η p.1 p.2)) (t : ℝ) :
    ContMDiff ITB IR ∞ (fun p : TB => actualHopfAffineConnection η t p.1 p.2) := by
  let A : TB → ℝ := fun p => actualHopfConnection p.1 p.2
  let q : TB → BB := tangentMap IT IB actualHopfRound
  let E : BB → ℝ := fun p => η p.1 p.2
  let F : ℝ × ℝ → ℝ := fun p => p.1 + t*p.2
  have hA : ContMDiff ITB IR ∞ A := actualHopfConnectionEvaluation_contMDiff
  have hq : ContMDiff ITB IBB ∞ q := actualHopfRound_contMDiff.contMDiff_tangentMap (by simp)
  have hC : ContMDiff ITB IR ∞ (E ∘ q) := hη.comp hq
  have hF : ContDiff ℝ ∞ F := by
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1 + t*p.2)
    have h₁ : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ) := contDiff_fst
    have h₂ : ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ) := contDiff_snd
    exact h₁.add (contDiff_const.mul h₂)
  have hp : ContMDiff ITB 𝓘(ℝ,ℝ × ℝ) ∞ (fun p : TB => (A p,E (q p))) :=
    hA.prodMk_space hC
  have he : F ∘ (fun p : TB => (A p,E (q p))) =
      (fun p : TB => actualHopfAffineConnection η t p.1 p.2) := by
    funext p
    exact (actualHopfAffineConnection_apply η t p.1 p.2).symm
  exact he ▸ (hF.contMDiff.comp hp)

theorem actualHopfAffineConnection_generator_one (η : ActualHopfBaseCovector) (t : ℝ) (z : HopfS3) :
    actualHopfAffineConnection η t z (actualHopfVerticalGenerator z) = 1 := by
  rw [actualHopfAffineConnection_apply,actualHopfVerticalGenerator_in_kernel,map_zero,mul_zero,
    add_zero,actualHopfConnection_generator_one]

private theorem fixedPhase_projected_derivative (g : RadianGroup) (z : HopfS3)
    (v : TangentSpace IT z) :
    mfderiv IT IB actualHopfRound (rotate g z) (mfderiv IT IT (rotate g) z v) =
      mfderiv IT IB actualHopfRound z v := by
  have hP : MDifferentiableAt IT IB actualHopfRound (rotate g z) :=
    actualHopfRound_contMDiff.mdifferentiableAt (by simp)
  have hR : MDifferentiableAt IT IT (rotate g) z :=
    (actualHopfConnection_rotate_contMDiff g).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply (f := rotate g) (g := actualHopfRound) z hP hR v
  have he : actualHopfRound ∘ rotate g = actualHopfRound :=
    funext (actualHopfRound_rotation g)
  rw [he] at h
  exact h.symm

theorem actualHopfAffineConnection_fixed_phase_invariant (η : ActualHopfBaseCovector)
    (t : ℝ) (g : RadianGroup) (z : HopfS3) (v : TangentSpace IT z) :
    actualHopfAffineConnection η t (rotate g z) (mfderiv IT IT (rotate g) z v) =
      actualHopfAffineConnection η t z v := by
  let u : ℂ := mfderiv IT IB actualHopfRound z v
  have hU : mfderiv IT IB actualHopfRound (rotate g z)
      (mfderiv IT IT (rotate g) z v) = u := fixedPhase_projected_derivative g z v
  have hη : η (actualHopfRound (rotate g z))
      (mfderiv IT IB actualHopfRound (rotate g z) (mfderiv IT IT (rotate g) z v)) =
      η (actualHopfRound z) u :=
    (congrArg (fun w : ℂ => η (actualHopfRound (rotate g z)) w) hU).trans
      (congrArg (fun b : HopfS2 => η b u) (actualHopfRound_rotation g z))
  rw [actualHopfAffineConnection_apply,actualHopfAffineConnection_apply,
    actualHopfConnection_fixed_phase_invariant,hη]

/-- Different actual base fields never give the same nonzero-time
affine translation, since the original native dπ is surjective. -/
theorem actualHopfAffineConnection_injective (t : ℝ) (ht : t ≠ 0) :
    Injective (fun η : ActualHopfBaseCovector => actualHopfAffineConnection η t) := by
  intro η θ he
  funext b
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨z,hz⟩ := actualHopfRound_surjective b
  let w : ℂ := u
  let u₀ : TangentSpace IB (actualHopfRound z) := w
  obtain ⟨v,hv⟩ := actualHopfRound_mfderiv_surjective z u₀
  have hE := congrArg (fun L : TangentSpace IT z →L[ℝ] ℝ => L v) (congrFun he z)
  rw [actualHopfAffineConnection_apply,actualHopfAffineConnection_apply] at hE
  have hmul : t * η (actualHopfRound z) (mfderiv IT IB actualHopfRound z v) =
      t * θ (actualHopfRound z) (mfderiv IT IB actualHopfRound z v) := add_left_cancel hE
  have hu : η (actualHopfRound z) u₀ = θ (actualHopfRound z) u₀ := by
    have w := mul_left_cancel₀ ht hmul
    rw [hv] at w
    exact w
  change η b w = θ b w
  exact (congrArg (fun b' : HopfS2 => η b' w) hz).symm.trans
    (hu.trans (congrArg (fun b' : HopfS2 => θ b' w) hz))

def actualHopfAffineHorizontalProjection (η : ActualHopfBaseCovector) (t : ℝ) (z : HopfS3) :
    TangentSpace IT z →L[ℝ] TangentSpace IT z :=
  ContinuousLinearMap.id ℝ (TangentSpace IT z) -
    (actualHopfAffineConnection η t z).smulRight (actualHopfVerticalGenerator z)

theorem actualHopfAffineHorizontalProjection_change (η : ActualHopfBaseCovector)
    (t : ℝ) (z : HopfS3) (v : TangentSpace IT z) :
    actualHopfAffineHorizontalProjection η t z v =
      actualHopfHorizontalProjection z v -
        (t * η (actualHopfRound z) (mfderiv IT IB actualHopfRound z v)) • actualHopfVerticalGenerator z := by
  change v - actualHopfAffineConnection η t z v • actualHopfVerticalGenerator z = _
  rw [actualHopfAffineConnection_apply,actualHopfHorizontalProjection_apply,add_smul,sub_sub]

theorem actualHopfAffineHorizontalProjection_horizontal (η : ActualHopfBaseCovector)
    (t : ℝ) (z : HopfS3) (v : TangentSpace IT z) :
    actualHopfAffineConnection η t z (actualHopfAffineHorizontalProjection η t z v) = 0 := by
  change actualHopfAffineConnection η t z
    (v - actualHopfAffineConnection η t z v • actualHopfVerticalGenerator z) = 0
  rw [map_sub,map_smul,actualHopfAffineConnection_generator_one,smul_eq_mul,mul_one,sub_self]

theorem actualHopfAffineHorizontalProjection_projects (η : ActualHopfBaseCovector)
    (t : ℝ) (z : HopfS3) (v : TangentSpace IT z) :
    mfderiv IT IB actualHopfRound z (actualHopfAffineHorizontalProjection η t z v) =
      mfderiv IT IB actualHopfRound z v := by
  change mfderiv IT IB actualHopfRound z
    (v - actualHopfAffineConnection η t z v • actualHopfVerticalGenerator z) = _
  rw [map_sub,map_smul,actualHopfVerticalGenerator_in_kernel,smul_zero,sub_zero]

#print axioms actualHopfAffineConnection_eval_contMDiff
#print axioms actualHopfAffineConnection_generator_one
#print axioms actualHopfAffineConnection_fixed_phase_invariant
#print axioms actualHopfAffineConnection_injective
#print axioms actualHopfAffineHorizontalProjection_change
#print axioms actualHopfAffineHorizontalProjection_horizontal
#print axioms actualHopfAffineHorizontalProjection_projects

end CannasHarness.Chapter25ActualHopfNativeAffineConnection
