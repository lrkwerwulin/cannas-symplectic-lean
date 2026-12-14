import CannasHarness.HW03ActualNativeCotangentScalarRay
import CannasHarness.HW03ActualNativeCotangentEulerClockCommutes
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff

/-! Cannas HW3(3), genuine zero section, zero scalar and base descent.
Use the verified positive-scale law; fixed points of the doubled
fiber scale are exactly zero covectors. The limit of the projected
positive-scale identity is taken in the original Hausdorff base,
not in an assumed Hausdorff ambient cotangent model. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle ContinuousLinearMap TopologicalSpace
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.HW03ActualCotangentEuler

open CannasHarness.Chapter20NativeCotangentExtChartOverlap
open CannasHarness.Smooth.Ch18ActualCotangentLift

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "CR" => NativeCot (E := E) (M := M)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,Fiber E)
local notation "DF" => (CR ≃ₘ⟮IC,IC⟯ CR)
local notation "D" => Fiber E

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeEulerFiberScale_zero_at (z : CR) :
    nativeEulerFiberScale 0 z = zeroCot (E := E) z.proj := by
  let p : D := z.snd
  have h : (0 : ℝ) • p = (0 : D) := zero_smul ℝ p
  exact congrArg (fun u : D => (⟨z.proj,u⟩ : CR)) h

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeEulerFiberScale_on_zeroCot (r : ℝ) (x : M) :
    nativeEulerFiberScale r (zeroCot (E := E) x) = zeroCot (E := E) x := by
  have h : r • (0 : D) = (0 : D) := smul_zero r
  exact congrArg (fun u : D => (⟨x,u⟩ : CR)) h

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeEulerFiberScale_fixed_two (z : CR) (h : nativeEulerFiberScale 2 z = z) :
    z = zeroCot (E := E) z.proj := by
  let readout : CR → D := fun u => u.snd
  let p := readout z
  have hp : (2 : ℝ) • p = p := congrArg readout h
  have h₂ : (2 : ℝ) • p = p+p := two_smul ℝ p
  have hAdd : p+p = p+0 := h₂.symm.trans (hp.trans (add_zero p).symm)
  have h0 : p = 0 := add_left_cancel hAdd
  exact congrArg (fun u : D => (⟨z.proj,u⟩ : CR)) h0

/-- The actual alpha-preserving map sends each actual zero covector
to the zero covector over its own actual image's base. -/
theorem nativeEuler_preserves_zeroCot [FiniteDimensional ℝ E]
    (G : DF) (hα : NativeEulerPreservesTautological G) (x : M) :
    G (zeroCot (E := E) x) = zeroCot ((G (zeroCot (E := E) x)).proj) := by
  have h := nativeEulerFiberScale_commutes_positive G hα 2 zero_lt_two (zeroCot (E := E) x)
  rw [nativeEulerFiberScale_on_zeroCot] at h
  exact nativeEulerFiberScale_fixed_two _ h.symm

/-- The true inverse preserves the same zero section as well. This
uses the same positive-scale identity and the actual injectivity of G,
not a supplied section inverse or a supplied base lift. -/
theorem nativeEuler_symm_preserves_zeroCot [FiniteDimensional ℝ E]
    (G : DF) (hα : NativeEulerPreservesTautological G) (x : M) :
    G.symm (zeroCot (E := E) x) = zeroCot ((G.symm (zeroCot (E := E) x)).proj) := by
  let z := G.symm (zeroCot (E := E) x)
  have hz : G z = zeroCot (E := E) x := G.apply_symm_apply (zeroCot (E := E) x)
  have hc := nativeEulerFiberScale_commutes_positive G hα 2 zero_lt_two z
  have H : G (nativeEulerFiberScale 2 z) = G z := by
    rw [hc,hz,nativeEulerFiberScale_on_zeroCot]
  exact nativeEulerFiberScale_fixed_two z (G.toEquiv.injective H)

/-- The pointwise base candidate is the actual restriction to the
actual zero section followed by the original native projection. -/
def nativeEulerBaseDown (G : DF) (x : M) : M :=
  (G (zeroCot (E := E) x)).proj

theorem nativeEulerBaseDown_smooth (G : DF) :
    ContMDiff IE IE ∞ (nativeEulerBaseDown G) := by
  let pr : CR → M := fun z => z.proj
  have hPr : ContMDiff IC IE ∞ pr :=
    Bundle.contMDiff_proj (fun x : M => CotFiber (E := E) x)
  exact hPr.comp (G.contMDiff.comp nativeCotangent_zero_section_smooth)

/-- The actual smooth base inverse is constructed by restriction of
the true inverse to the same genuine zero section. -/
def nativeEulerBaseDownDiffeomorph [FiniteDimensional ℝ E]
    (G : DF) (hα : NativeEulerPreservesTautological G) : M ≃ₘ⟮IE,IE⟯ M where
  toFun := nativeEulerBaseDown G
  invFun := nativeEulerBaseDown G.symm
  left_inv x := by
    have h₀ : G (zeroCot (E := E) x) = zeroCot (nativeEulerBaseDown G x) :=
      nativeEuler_preserves_zeroCot G hα x
    exact congrArg (fun z : CR => z.proj)
      ((congrArg (fun z : CR => G.symm z) h₀).symm.trans
        (G.symm_apply_apply (zeroCot (E := E) x)))
  right_inv x := by
    have h₀ : G.symm (zeroCot (E := E) x) = zeroCot (nativeEulerBaseDown G.symm x) :=
      nativeEuler_symm_preserves_zeroCot G hα x
    exact congrArg (fun z : CR => z.proj)
      ((congrArg (fun z : CR => G z) h₀).symm.trans
        (G.apply_symm_apply (zeroCot (E := E) x)))
  contMDiff_toFun := nativeEulerBaseDown_smooth G
  contMDiff_invFun := nativeEulerBaseDown_smooth G.symm

/-- Genuine preservation of the original projection: the only
Hausdorff uniqueness invoked is in M, after projecting the verified
positive-fiber-scale identity and taking the right limit at zero. -/
theorem nativeEulerBaseDown_projection [FiniteDimensional ℝ E] [T2Space M]
    (G : DF) (hα : NativeEulerPreservesTautological G) (z : CR) :
    nativeEulerBaseDown G z.proj = (G z).proj := by
  let F : ℝ → M := fun r => (G (nativeEulerFiberScale r z)).proj
  let B : ℝ → M := fun _ => (G z).proj
  let l : Filter ℝ := 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)
  haveI : NeBot l := nhdsWithin_Ioi_neBot (show (0 : ℝ) ≤ 0 from le_rfl)
  have hQ : Continuous (fun r : ℝ => nativeEulerFiberScale r z) :=
    nativeCotangent_explicit_scalar_ray_continuous z
  have hP : Continuous (fun u : CR => u.proj) :=
    FiberBundle.continuous_proj (Fiber E) (fun x : M => CotFiber (E := E) x)
  have hCont : Continuous F := hP.comp (G.continuous.comp hQ)
  have hF : Tendsto F l (𝓝 (F 0)) :=
    hCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hB : Tendsto B l (𝓝 ((G z).proj)) := tendsto_const_nhds
  have hR : ∀ᶠ r in l, 0 < r := self_mem_nhdsWithin
  have hEq : F =ᶠ[l] B := by
    filter_upwards [hR] with r hr
    change (G (nativeEulerFiberScale r z)).proj = (G z).proj
    calc
      _ = (nativeEulerFiberScale r (G z)).proj :=
        congrArg (fun u : CR => u.proj) (nativeEulerFiberScale_commutes_positive G hα r hr z)
      _ = _ := rfl
  have hh : F 0 = (G z).proj := tendsto_nhds_unique_of_eventuallyEq hF hB hEq
  change (G (nativeEulerFiberScale 0 z)).proj = (G z).proj at hh
  rw [nativeEulerFiberScale_zero_at] at hh
  exact hh

/-- Literal zero scalar in the original homogeneous formula. It is
separate from the earlier positive case and says nothing about a
negative scalar or the eventual fiber-linear description. -/
theorem nativeEulerFiberScale_commutes_zero [FiniteDimensional ℝ E] [T2Space M]
    (G : DF) (hα : NativeEulerPreservesTautological G) (z : CR) :
    G (nativeEulerFiberScale 0 z) = nativeEulerFiberScale 0 (G z) := by
  rw [nativeEulerFiberScale_zero_at z, nativeEulerFiberScale_zero_at (G z)]
  exact (nativeEuler_preserves_zeroCot G hα z.proj).trans
    (congrArg (zeroCot (E := E) (M := M)) (nativeEulerBaseDown_projection G hα z))

theorem nativeEulerBaseDownDiffeomorph_projection [FiniteDimensional ℝ E] [T2Space M]
    (G : DF) (hα : NativeEulerPreservesTautological G) :
    (nativeEulerBaseDownDiffeomorph G hα) ∘ (fun z : CR => z.proj) =
      (fun z : CR => z.proj) ∘ G :=
  funext (nativeEulerBaseDown_projection G hα)

#print axioms nativeEulerFiberScale_zero_at
#print axioms nativeEuler_preserves_zeroCot
#print axioms nativeEuler_symm_preserves_zeroCot
#print axioms nativeEulerBaseDownDiffeomorph
#print axioms nativeEulerBaseDown_projection
#print axioms nativeEulerFiberScale_commutes_zero
#print axioms nativeEulerBaseDownDiffeomorph_projection
end CannasHarness.Smooth.HW03ActualCotangentEuler
