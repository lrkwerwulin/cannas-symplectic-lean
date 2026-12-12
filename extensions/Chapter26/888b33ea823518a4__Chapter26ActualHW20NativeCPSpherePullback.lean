import CannasHarness.Chapter26ActualHW20NativeCPGlobalSymplectic
import CannasHarness.Chapter26ActualHW20NativeCPMomentZeroQuotient

/-!
# The actual sphere projection is submersive and pulls back original FS

The radial real direction is in the kernel of the actual ambient
projection derivative. This permits every projective tangent vector
to be lifted through the true tangent map of the actual sphere.
The form comparison is on those native tangent vectors.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 6900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Metric Module
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Smooth.Ch26HW20NativeCP
open Ch26HW20Hopf
open scoped CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch26HW20NativeCP

local instance hw20SphereRealInner (m : ℕ) : InnerProductSpace ℝ (RoundC m) :=
  InnerProductSpace.rclikeToReal ℂ (RoundC m)

local instance hw20SphereRealDim (m : ℕ) :
    Fact (finrank ℝ (RoundC m) = (2*m+1)+1) := ⟨by
  rw [finrank_real_of_complex,finrank_euclideanSpace,Fintype.card_fin]
  omega⟩

variable (n : ℕ)
local notation "E" => EuclideanSpace ℂ (Fin (n+1))
local notation "A" => EuclideanSpace ℂ (Fin n)
local notation "P" => HW20NativeCP n
local notation "F" => HW20CPModel n
local notation "S" => BookRoundSphere n
local notation "IT" => 𝓡 (2*n+1)
local notation "IP" => 𝓘(ℝ,F)
local notation "IA" => 𝓘(ℝ,A)
local notation "IE" => 𝓘(ℝ,E)

def hw20CPSphereProjection : S → P :=
  hw20CPProjection n ∘ (Subtype.val : S → E)

private theorem hw20TrueSpherePoint_ne_zero (p : S) : p.val ≠ 0 :=
  norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp p.property).symm ▸ one_ne_zero)

theorem hw20CPSphereProjection_smooth :
    ContMDiff IT IP ∞ (hw20CPSphereProjection n) := by
  intro p
  exact (hw20CPProjection_contMDiffAt p.val (hw20TrueSpherePoint_ne_zero n p)).comp p
    (contMDiff_coe_sphere (m := ∞) (n := 2*n+1)).contMDiffAt

private theorem hw20CPProjection_mfderiv_radial (z : E) (hz : z ≠ 0) :
    mfderiv IE IP (hw20CPProjection n) z z = 0 := by
  obtain ⟨i,hi⟩ := hw20CP_some_nonzero_pivot z hz
  let C := hw20CPAffine i
  let L : E →L[ℝ] F := mfderiv IE IP (hw20CPProjection n) z
  let D : F →L[ℝ] A := mfderiv IP IA C (hw20CPProjection n z)
  have hd : C.MDifferentiable IP IA :=
    ⟨fun q hq => ((hw20CPAffine_contMDiffAt i q hq).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
      fun q _ => ((hw20CPAffine_symm_contMDiff i q).mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩
  have hiC : hw20CPProjection n z ∈ C.source := hw20CPProjection_chart_source i z hi
  have hinj : Function.Injective D := hd.mfderiv_injective hiC
  have hd₁ := hw20CPProjection_mfderiv_chart i z hi
  have hd₀ : (fderiv ℝ (bookDehomog i) z) z = 0 := by
    apply WithLp.ofLp_injective
    funext j
    change (fderiv ℝ (bookDehomog i) z z) j = 0
    rw [fderiv_bookDehomog_real_eval i z z hi,sub_self,zero_div]
  change L z = 0
  apply hinj
  exact (congrArg (fun M : E →L[ℝ] A => M z) hd₁).trans (hd₀.trans D.map_zero.symm)

theorem hw20CPSphereProjection_mfderiv (p : S) :
    (show TangentSpace IT p →L[ℝ] F from mfderiv IT IP (hw20CPSphereProjection n) p) =
      (show E →L[ℝ] F from mfderiv IE IP (hw20CPProjection n) p.val).comp (bookSphereInclD n p) := by
  have hf := (hw20CPProjection_contMDiffAt p.val (hw20TrueSpherePoint_ne_zero n p)).mdifferentiableAt (by simp)
  have hi := (contMDiff_coe_sphere (m := ∞) (n := 2*n+1)).mdifferentiableAt (x := p) (by simp)
  exact mfderiv_comp p hf hi

/-- Actual tangent surjectivity, yielding the correct smooth quotient
rather than only a homeomorphism of orbit sets. -/
theorem hw20CPSphereProjection_submersive (p : S) :
    Function.Surjective (mfderiv IT IP (hw20CPSphereProjection n) p) := by
  let z := p.val
  let L : E →L[ℝ] F := mfderiv IE IP (hw20CPProjection n) z
  have hL : Function.Surjective L := hw20CPProjection_mfderiv_surjective z (hw20TrueSpherePoint_ne_zero n p)
  intro w
  obtain ⟨v,hv⟩ := hL w
  let u := v - inner ℝ z v • z
  have hz : inner ℝ z z = 1 := by
    rw [real_inner_self_eq_norm_sq,(mem_sphere_zero_iff_norm.mp p.property : ‖z‖ = 1),one_pow]
  have hu : inner ℝ z u = 0 := by
    unfold u
    rw [inner_sub_right,real_inner_smul_right,hz,mul_one,sub_self]
  have hRange : u ∈ (bookSphereInclD n p).range := by
    rw [bookSphereInclD,range_mfderiv_coe_sphere]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hu
  obtain ⟨t,ht⟩ := hRange
  have hRadial : L z = 0 := hw20CPProjection_mfderiv_radial n z (hw20TrueSpherePoint_ne_zero n p)
  have hLu : L u = w := by
    unfold u
    rw [map_sub,map_smul,hRadial,smul_zero,sub_zero,hv]
  refine ⟨t,?_⟩
  exact (congrArg (fun M : TangentSpace IT p →L[ℝ] F => M t)
    (hw20CPSphereProjection_mfderiv n p)).trans ((congrArg L ht).trans hLu)

/-- Literal i/2 logarithmic projective form agrees with the original
flat symplectic two-form on every true tangent pair of the unit sphere. -/
theorem hw20CPSphereProjection_pullback (p : S) (u v : TangentSpace IT p) :
    Form.eval₂ (Form.pullback (hw20CPSphereProjection n) (hw20OriginalFubiniStudy n).form) p u v =
      bookStandardOmegaEval (bookSphereInclD n p u) (bookSphereInclD n p v) := by
  let L : E →L[ℝ] F := mfderiv IE IP (hw20CPProjection n) p.val
  let D := bookSphereInclD n p
  let C : TangentSpace IT p →L[ℝ] F := mfderiv IT IP (hw20CPSphereProjection n) p
  have hC : C = L.comp D := hw20CPSphereProjection_mfderiv n p
  have hp := hw20NativeCPFS_homogeneous_pullback p.val (hw20TrueSpherePoint_ne_zero n p)
  have hp' : (hw20NativeCPFS n (hw20CPProjection n p.val)).compContinuousLinearMap L =
      hw20HomogeneousRealFS n p.val := hp
  change hw20NativeCPFS n (hw20CPProjection n p.val) (C ∘ ![u,v]) = _
  have hC' : C ∘ ![u,v] = L ∘ D ∘ ![u,v] := by
    funext k
    exact congrArg (fun M : TangentSpace IT p →L[ℝ] F => M (![u,v] k)) hC
  rw [hC']
  change ((hw20NativeCPFS n (hw20CPProjection n p.val)).compContinuousLinearMap L) (D ∘ ![u,v]) = _
  rw [hp']
  have hT := congrArg Complex.re (homework20_2_actual_ambient_restriction n p u v)
  exact hT

#print axioms hw20CPSphereProjection_smooth
#print axioms hw20CPSphereProjection_mfderiv
#print axioms hw20CPSphereProjection_submersive
#print axioms hw20CPSphereProjection_pullback
end CannasHarness.Smooth.Ch26HW20NativeCP
