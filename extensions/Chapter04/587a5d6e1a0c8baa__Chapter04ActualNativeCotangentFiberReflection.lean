import CannasHarness.Chapter04ActualNativeCotangentProductDiffeomorph
import CannasHarness.Chapter18ActualNativeCotangentZeroTimeGerm

/-! Actual fiber reflection on the original native cotangent bundle,
not a positive Euler time, on the existing native cotangent carrier. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Bundle
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Ch04ActualCotangentProduct
open CannasHarness.Chapter20NativeCotangentExtChartOverlap
open CannasHarness.Smooth.Ch18ActualCotangentLift

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

local notation "TX" => NativeCot (E := E) (M := X)
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod IE 𝓘(ℝ,CDual E)
local notation "IP" => 𝓘(ℝ,CPhase E)

def nativeCotangentReflect (z : TX) : TX := ⟨z.proj,-z.snd⟩

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem nativeCotangentReflect_involutive (z : TX) :
    nativeCotangentReflect (nativeCotangentReflect z) = z := by
  rcases z with ⟨x,v⟩
  exact congrArg (fun q : CDual E => (⟨x,q⟩ : TX)) (neg_neg (v : CDual E))

theorem nativeCotangentReflect_in_chart (a : X) (z : TX)
    (hz : z.proj ∈ (chartAt E a).source) :
    cotExtChart (E := E) a (nativeCotangentReflect z) =
      negateFiberPhase (cotExtChart (E := E) a z) := by
  have hr : (nativeCotangentReflect z).proj ∈ (chartAt E a).source := hz
  rw [cotExt_apply,cotExt_apply,cotChart_explicit a (nativeCotangentReflect z) hr,
    cotChart_explicit a z hz]
  let p : CDual E := z.snd
  let J : E →L[ℝ] E := mfderiv IE IE (chartAt E a).symm (chartAt E a z.proj)
  change (chartAt E a z.proj,(-p).comp J) = (chartAt E a z.proj,-(p.comp J))
  refine Prod.ext rfl ?_
  apply ContinuousLinearMap.ext
  intro u
  rfl

theorem nativeCotangentReflect_contMDiff : ContMDiff IC IC ∞ (nativeCotangentReflect : TX → TX) := by
  intro z
  let a := z.proj
  let K := cotExtChart (E := E) a
  let J : CPhase E →L[ℝ] CPhase E := negateFiberPhase
  let T : TX → TX := nativeCotangentReflect
  have hsrc : z ∈ K.source := cotSingle_ext_source a z (mem_chart_source E a)
  have hso : IsOpen K.source := isOpen_extChartAt_source _
  have hK : ContMDiffAt IC IP ∞ K z :=
    cotActualExt_smoothAt_source IC (zeroCot (E := E) a) z hsrc
  have hsource (w : TX) (hw : w ∈ K.source) : T w ∈ K.source := by
    apply (cotActualExt_source_iff a (T w)).2
    exact (cotActualExt_source_iff a w).1 hw
  have hchart (w : TX) (hw : w ∈ K.source) : K (T w) = J (K w) :=
    nativeCotangentReflect_in_chart a w ((cotActualExt_source_iff a w).1 hw)
  have ht : J (K z) ∈ K.target := (hchart z hsrc) ▸ K.map_source (hsource z hsrc)
  have hOut : ContMDiffAt IP IC ∞ K.symm (J (K z)) :=
    ((contMDiffOn_extChartAt_symm (I := IC) (n := ∞) (zeroCot (E := E) a))
      _ ht).contMDiffAt ((isOpen_extChartAt_target _).mem_nhds ht)
  have hJ : ContMDiffAt IP IP ∞ J (K z) := J.contDiff.contDiffAt.contMDiffAt
  have h : ContMDiffAt IC IC ∞ (K.symm ∘ J ∘ K) z := hOut.comp z (hJ.comp z hK)
  have hl : T =ᶠ[𝓝 z] K.symm ∘ J ∘ K := by
    filter_upwards [hso.mem_nhds hsrc] with w hw
    exact (K.left_inv (hsource w hw)).symm.trans (congrArg K.symm (hchart w hw))
  exact h.congr_of_eventuallyEq hl

def cotangentReflection : TX ≃ₘ⟮IC,IC⟯ TX where
  toFun := nativeCotangentReflect
  invFun := nativeCotangentReflect
  left_inv := nativeCotangentReflect_involutive
  right_inv := nativeCotangentReflect_involutive
  contMDiff_toFun := nativeCotangentReflect_contMDiff
  contMDiff_invFun := nativeCotangentReflect_contMDiff

theorem nativeCotangentReflect_tautological (z : TX) (u : TangentSpace IC z) :
    nativeCotangentClockTautological (nativeCotangentReflect z)
      (mfderiv IC IC nativeCotangentReflect z u) = -nativeCotangentClockTautological z u := by
  let p := fun v : TX => v.proj
  let T := nativeCotangentReflect (E := E) (X := X)
  have hp : ContMDiff IC IE ∞ p := Bundle.contMDiff_proj (fun x : X => CotFiber (E := E) x)
  have hT : ContMDiff IC IC ∞ T := nativeCotangentReflect_contMDiff
  have he : p ∘ T = p := rfl
  have hC := mfderiv_comp z ((hp (T z)).mdifferentiableAt (by simp))
    ((hT z).mdifferentiableAt (by simp))
  have hf : (mfderiv IC IE (p ∘ T) z : CPhase E →L[ℝ] E) = mfderiv IC IE p z :=
    mfderiv_congr he
  have hv := congrArg (fun L : CPhase E →L[ℝ] E => L u) (hC.symm.trans hf)
  let q : CDual E := z.snd
  change (-q) (mfderiv IC IE p (T z) (mfderiv IC IC T z u)) = -(q (mfderiv IC IE p z u))
  exact (congrArg (fun w : E => (-q) w)
    (show mfderiv IC IE p (T z) (mfderiv IC IC T z u) = mfderiv IC IE p z u from hv)).trans rfl

#print axioms nativeCotangentReflect_involutive
#print axioms cotangentReflection
#print axioms nativeCotangentReflect_tautological
end CannasHarness.Smooth.Ch04ActualCotangentProduct
