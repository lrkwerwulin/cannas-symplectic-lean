import CannasHarness.Chapter17ActualFlatComplexTorusTranslationAtlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! The actual covering projection differential gives a globally
well-defined, invertible translation frame on the genuine lattice
quotient. Both inverse identities use the actual period box charts. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

noncomputable section
open Set Function Filter
open scoped ContDiff Manifold Topology

namespace CannasHarness.Ch17ActualFlatComplexTorus

variable {n : ℕ}
local notation "I₀" => 𝓘(ℝ,FlatTorusComplexPlane n)

theorem flatTorusBoxChart_mem_native_real_maximal (L : FlatTorusMark n) (a : FlatTorusComplexPlane n) :
    flatTorusBoxChart L a ∈ IsManifold.maximalAtlas I₀ ∞ (ActualFlatComplexTorus L) :=
  IsManifold.subset_maximalAtlas
    (show flatTorusBoxChart L a ∈ atlas (FlatTorusComplexPlane n) (ActualFlatComplexTorus L) from ⟨a,rfl⟩)

theorem flatTorusProjection_native_contMDiff (L : FlatTorusMark n) :
    ContMDiff I₀ I₀ ∞ (flatTorusProjection L) := by
  intro z
  have hz : z ∈ (flatTorusBoxChart L z).target := flatTorus_mem_own_box L z
  have h := contMDiffOn_extend_symm (flatTorusBoxChart_mem_native_real_maximal L z)
  change ContMDiffOn I₀ I₀ ∞ (flatTorusProjection L) (id '' (flatTorusBoxChart L z).target) at h
  rw [Set.image_id] at h
  exact h.contMDiffAt ((flatTorusBoxChart L z).open_target.mem_nhds hz)

theorem flatTorusBoxChart_native_contMDiffAt (L : FlatTorusMark n) (a : FlatTorusComplexPlane n)
    (q : ActualFlatComplexTorus L) (hq : q ∈ (flatTorusBoxChart L a).source) :
    ContMDiffAt I₀ I₀ ∞ (flatTorusBoxChart L a) q := by
  have h := contMDiffAt_extend (flatTorusBoxChart_mem_native_real_maximal L a) hq
  exact h

theorem flatTorusBoxChart_projection_native_inverse_jets (L : FlatTorusMark n)
    (a z : FlatTorusComplexPlane n) (hz : z ∈ flatTorusBox L a) :
    let q := flatTorusProjection L z
    let D := mfderiv I₀ I₀ (flatTorusProjection L) z
    let K := mfderiv I₀ I₀ (flatTorusBoxChart L a) q
    K.comp D = ContinuousLinearMap.id ℝ (FlatTorusComplexPlane n) ∧
      D.comp K = ContinuousLinearMap.id ℝ (TangentSpace I₀ q) := by
  let Q := flatTorusProjection L
  let C := flatTorusBoxChart L a
  let q := Q z
  have hq : q ∈ C.source := by
    rw [show C.source = Q '' flatTorusBox L a from flatTorusBoxChart_source L a]
    exact mem_image_of_mem _ hz
  have hπ (x : FlatTorusComplexPlane n) : MDifferentiableAt I₀ I₀ Q x :=
    (flatTorusProjection_native_contMDiff L).contMDiffAt.mdifferentiableAt (by simp)
  have hC : MDifferentiableAt I₀ I₀ C q :=
    (flatTorusBoxChart_native_contMDiffAt L a q hq).mdifferentiableAt (by simp)
  have e₁ : (C : ActualFlatComplexTorus L → FlatTorusComplexPlane n) ∘ Q =ᶠ[𝓝 z] id := by
    filter_upwards [(flatTorusBox_open L a).mem_nhds hz] with x hx
    exact flatTorusBoxChart_projection L a x hx
  have e₂ : Q ∘ (C : ActualFlatComplexTorus L → FlatTorusComplexPlane n) =ᶠ[𝓝 q] id := by
    filter_upwards [C.open_source.mem_nhds hq] with p hp
    exact C.left_inv hp
  have h₁ := e₁.mfderiv_eq (I:=I₀) (I':=I₀)
  have h₂ := e₂.mfderiv_eq (I:=I₀) (I':=I₀)
  rw [mfderiv_comp (f:=Q) (g:=C) z hC (hπ z),mfderiv_id] at h₁
  rw [mfderiv_comp (f:=C) (g:=Q) q (hπ (C q)) hC,mfderiv_id] at h₂
  have hCq : C q=z := flatTorusBoxChart_projection L a z hz
  rw [hCq] at h₂
  exact ⟨h₁,h₂⟩

theorem flatTorusProjection_native_derivative_period (L : FlatTorusMark n)
    (z v : FlatTorusComplexPlane n) (hv : v ∈ flatTorusLattice L) :
    (mfderiv I₀ I₀ (flatTorusProjection L) (z+v) : FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n) =
      mfderiv I₀ I₀ (flatTorusProjection L) z := by
  let Q := flatTorusProjection L
  let F : FlatTorusComplexPlane n → FlatTorusComplexPlane n := fun x => x+v
  have hF : HasFDerivAt F (ContinuousLinearMap.id ℝ (FlatTorusComplexPlane n)) z :=
    (hasFDerivAt_id (𝕜:=ℝ) z).add_const v
  have hQ : MDifferentiableAt I₀ I₀ Q (F z) :=
    (flatTorusProjection_native_contMDiff L).contMDiffAt.mdifferentiableAt (by simp)
  have he : Q ∘ F = Q := funext fun x => flatTorusProjection_period L x v hv
  have h := mfderiv_comp z hQ hF.differentiableAt.mdifferentiableAt
  rw [he,mfderiv_eq_fderiv,hF.fderiv] at h
  let D (x : FlatTorusComplexPlane n) : FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n :=
    mfderiv I₀ I₀ Q x
  change D z = (D (z+v)).comp (ContinuousLinearMap.id ℝ (FlatTorusComplexPlane n)) at h
  rw [ContinuousLinearMap.comp_id] at h
  exact h.symm

private def flatTorusFrameRepresentative (L : FlatTorusMark n) (p : ActualFlatComplexTorus L) :
    FlatTorusComplexPlane n :=
  Classical.choose ((flatTorusProjection_open_quotient L).surjective p)

private theorem flatTorusFrameRepresentative_projection (L : FlatTorusMark n)
    (p : ActualFlatComplexTorus L) :
    flatTorusProjection L (flatTorusFrameRepresentative L p) = p :=
  Classical.choose_spec ((flatTorusProjection_open_quotient L).surjective p)

def flatTorusNativeFrame (L : FlatTorusMark n) (p : ActualFlatComplexTorus L) :
    FlatTorusComplexPlane n →L[ℝ] TangentSpace I₀ p :=
  mfderiv I₀ I₀ (flatTorusProjection L) (flatTorusFrameRepresentative L p)

def flatTorusNativeReadout (L : FlatTorusMark n) (p : ActualFlatComplexTorus L) :
    TangentSpace I₀ p →L[ℝ] FlatTorusComplexPlane n :=
  mfderiv I₀ I₀ (flatTorusBoxChart L (flatTorusFrameRepresentative L p)) p

theorem flatTorusNativeFrame_exact_inverse (L : FlatTorusMark n) (p : ActualFlatComplexTorus L) :
    (flatTorusNativeReadout L p).comp (flatTorusNativeFrame L p) =
      ContinuousLinearMap.id ℝ (FlatTorusComplexPlane n) ∧
    (flatTorusNativeFrame L p).comp (flatTorusNativeReadout L p) =
      ContinuousLinearMap.id ℝ (TangentSpace I₀ p) := by
  let z := flatTorusFrameRepresentative L p
  have hp : flatTorusProjection L z = p := flatTorusFrameRepresentative_projection L p
  have h := flatTorusBoxChart_projection_native_inverse_jets L z z (flatTorus_mem_own_box L z)
  let D : FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n :=
    mfderiv I₀ I₀ (flatTorusProjection L) z
  let K (q : ActualFlatComplexTorus L) : FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n :=
    mfderiv I₀ I₀ (flatTorusBoxChart L z) q
  change (K (flatTorusProjection L z)).comp D = ContinuousLinearMap.id ℝ (FlatTorusComplexPlane n) ∧
    D.comp (K (flatTorusProjection L z)) = ContinuousLinearMap.id ℝ (FlatTorusComplexPlane n) at h
  rw [hp] at h
  exact h

theorem flatTorusNativeFrame_projection_exact (L : FlatTorusMark n) (z : FlatTorusComplexPlane n) :
    flatTorusNativeFrame L (flatTorusProjection L z) =
      mfderiv I₀ I₀ (flatTorusProjection L) z := by
  let p := flatTorusProjection L z
  let a := flatTorusFrameRepresentative L p
  have ha : flatTorusProjection L a = p := flatTorusFrameRepresentative_projection L p
  have hv : z-a ∈ flatTorusLattice L := (flatTorusProjection_eq_iff L z a).1 ha.symm
  have h := flatTorusProjection_native_derivative_period L a (z-a) hv
  have hz : a+(z-a)=z := by abel
  change (mfderiv I₀ I₀ (flatTorusProjection L) a : FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n) =
    mfderiv I₀ I₀ (flatTorusProjection L) z
  change (mfderiv I₀ I₀ (flatTorusProjection L) (a+(z-a)) :
    FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n) = mfderiv I₀ I₀ (flatTorusProjection L) a at h
  rw [hz] at h
  exact h.symm

#print axioms flatTorusBoxChart_mem_native_real_maximal
#print axioms flatTorusProjection_native_contMDiff
#print axioms flatTorusBoxChart_native_contMDiffAt
#print axioms flatTorusBoxChart_projection_native_inverse_jets
#print axioms flatTorusProjection_native_derivative_period
#print axioms flatTorusNativeFrame_exact_inverse
#print axioms flatTorusNativeFrame_projection_exact

end CannasHarness.Ch17ActualFlatComplexTorus
