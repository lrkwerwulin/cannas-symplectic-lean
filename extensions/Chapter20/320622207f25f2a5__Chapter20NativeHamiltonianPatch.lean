import CannasHarness.Chapter20NativeLegendrePartial

/-!
Cannas da Silva §20.3, PDF131 p.123 b001, b002 and b005:
the printed Hamiltonian value on one actual native cotangent chart patch.
The value pairs the genuine covector with the genuine inverse tangent vector
on the same physical fiber. There is no global or off-patch assertion.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter Topology Bundle
open scoped ContDiff Manifold

noncomputable section

namespace CannasHarness.Chapter20NativeHamiltonianPatch

open CannasHarness.Chapter20ActualJointLegendre
open CannasHarness.Chapter20ActualLocalHamiltonian
open CannasHarness.Chapter20NativeCotangentExtChartOverlap
open CannasHarness.Chapter20NativeFiberLegendre
open CannasHarness.Chapter20NativeLegendrePartial

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E)
local notation "TR" => TangentBundle IE M
local notation "D" => Covector E
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,D)
local notation "CR" => NativeCot (E := E) (M := M)

/-- The original covector evaluated on the original tangent vector, using
their verified physical base equality to compare the dependent types. -/
def sameFiberPair (w : CR) (z : TR) (he : z.proj = w.proj) : ℝ :=
  w.snd (he ▸ z.snd)

/-- The dual and tangent stock charts express the same native evaluation. -/
theorem actual_pairing_in_the_same_native_charts (p : M) (w : CR) (z : TR)
    (hw : w.proj ∈ (chartAt E p).source) (he : z.proj = w.proj) :
    sameFiberPair w z he = (cotExtChart p w).2 (tanExtChart p z).2 := by
  rcases w with ⟨x,ξ⟩
  rcases z with ⟨y,v⟩
  change y = x at he
  subst y
  let T := tangentTriv (E := E) p
  have hx : x ∈ (chartAt E p).source := hw
  have hxT : x ∈ T.baseSet := by simpa only [T,tangentTriv_base] using hx
  have hB : T.symmL ℝ x = mfderiv IE IE (chartAt E p).symm (chartAt E p x) := by
    simpa only [T,tangentTriv,extChartAt_coe_symm,extChartAt_coe,modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm,range_id,mfderivWithin_univ,Function.comp_id,Function.id_comp]
      using (TangentBundle.symmL_trivializationAt (I := IE) hx)
  rw [cotExt_apply,cotChart_explicit p _ hw,tanExtChart_explicit p _ hx]
  change ξ v = ξ (mfderiv IE IE (chartAt E p).symm (chartAt E p x)
    (T.continuousLinearMapAt ℝ x v))
  have hComp := T.symmL_continuousLinearMapAt (R := ℝ) hxT v
  have hEval : ξ (T.symmL ℝ x (T.continuousLinearMapAt ℝ x v)) =
      ξ (mfderiv IE IE (chartAt E p).symm (chartAt E p x)
        (T.continuousLinearMapAt ℝ x v)) :=
    congrArg (fun B : E →L[ℝ] TangentSpace IE x => ξ (B (T.continuousLinearMapAt ℝ x v))) hB
  exact (congrArg (fun a : TangentSpace IE x => ξ a) hComp).symm.trans hEval

variable [CompleteSpace E]

/-- Actual Hamiltonian on the native cotangent patch. Outside it the chosen
value is merely a default so that the map has a total function type. -/
def nativeHamiltonianPatch (p : M) (F : TR → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (tanExtChart (E := E) p).source)
    (hb : FibersBijective (chartAt E p).target (chartLagrangian p F))
    (hn : FibersRegular (chartAt E p).target (chartLagrangian p F)) (w : CR) : ℝ := by
  classical
  exact if hw : w.proj ∈ (chartAt E p).source then
    let z := (nativeLegendrePatch p F hf hb hn).symm w
    sameFiberPair w z (nativeLegendrePatch_inverse_base p F hf hb hn w hw) - F z
  else 0

theorem nativeHamiltonianPatch_value (p : M) (F : TR → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (tanExtChart (E := E) p).source)
    (hb : FibersBijective (chartAt E p).target (chartLagrangian p F))
    (hn : FibersRegular (chartAt E p).target (chartLagrangian p F))
    (w : CR) (hw : w.proj ∈ (chartAt E p).source) :
    let z := (nativeLegendrePatch p F hf hb hn).symm w
    nativeHamiltonianPatch p F hf hb hn w =
      sameFiberPair w z (nativeLegendrePatch_inverse_base p F hf hb hn w hw) - F z := by
  classical
  rw [nativeHamiltonianPatch,dif_pos hw]

/-- The value constructed on the native carrier agrees with the original
coordinate Hamiltonian expressed by the actual cotangent chart. -/
theorem nativeHamiltonianPatch_actual_chart (p : M) (F : TR → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (tanExtChart (E := E) p).source)
    (hb : FibersBijective (chartAt E p).target (chartLagrangian p F))
    (hn : FibersRegular (chartAt E p).target (chartLagrangian p F))
    (w : CR) (hw : w.proj ∈ (chartAt E p).source) :
    nativeHamiltonianPatch p F hf hb hn w =
      hamiltonianOn (chartAt E p).target (chartLagrangian p F) hb (cotExtChart p w) := by
  let z := (nativeLegendrePatch p F hf hb hn).symm w
  have hbase : z.proj = w.proj := nativeLegendrePatch_inverse_base p F hf hb hn w hw
  have hz : z ∈ (tanExtChart (E := E) p).source := by
    rw [tanExtChart_source]
    change z.proj ∈ (chartAt E p).source
    exact hbase.symm ▸ hw
  have hcoords : tanExtChart p z =
      localInverse (chartAt E p).target (chartLagrangian p F) hb (cotExtChart p w) :=
    nativeLegendrePatch_inverse_coordinate p F hf hb hn w hw
  have hF : chartLagrangian p F (tanExtChart p z) = F z :=
    congrArg F ((tanExtChart (E := E) p).left_inv hz)
  rw [nativeHamiltonianPatch_value p F hf hb hn w hw]
  change sameFiberPair w z hbase - F z = _
  unfold hamiltonianOn
  rw [← hcoords,hF,actual_pairing_in_the_same_native_charts p w z hw hbase]

/-- Intrinsic smoothness on the exact physical patch in the original stock
cotangent manifold, not just smoothness of a coordinate expression. -/
theorem nativeHamiltonianPatch_actual_smooth (p : M) (F : TR → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (tanExtChart (E := E) p).source)
    (hb : FibersBijective (chartAt E p).target (chartLagrangian p F))
    (hn : FibersRegular (chartAt E p).target (chartLagrangian p F)) :
    ContMDiffOn IC 𝓘(ℝ,ℝ) ∞ (nativeHamiltonianPatch p F hf hb hn : CR → ℝ)
      (nativeLegendrePatch p F hf hb hn).target := by
  have hC : ContMDiffOn IC 𝓘(ℝ,E × D) ∞ (cotExtChart (E := E) p)
      (cotExtChart (E := E) p).source := by
    simpa only [cotExtChart,extChartAt_source] using
      (contMDiffOn_extChartAt (I := IC) (n := ∞) (x := zeroCot (E := E) p))
  have hH : ContMDiffOn 𝓘(ℝ,E × D) 𝓘(ℝ,ℝ) ∞
      (hamiltonianOn (chartAt E p).target (chartLagrangian p F) hb)
      (cotExtChart (E := E) p).target := by
    rw [cotExtChart_target_product]
    exact (hamiltonianOn_smooth (chartAt E p).target (chartLagrangian p F)
      (chartAt E p).open_target (chartLagrangian_smooth_on p F hf) hb hn).contMDiffOn
  change ContMDiffOn IC 𝓘(ℝ,ℝ) ∞ (nativeHamiltonianPatch p F hf hb hn : CR → ℝ)
    (cotExtChart (E := E) p).source
  refine (hH.comp hC (cotExtChart (E := E) p).mapsTo).congr ?_
  intro w hw
  have hx : w.proj ∈ (chartAt E p).source := by
    rwa [cotExtChart_source_patch] at hw
  exact nativeHamiltonianPatch_actual_chart p F hf hb hn w hx

/-- The actual native forward fiber derivative sends the physical tangent
vector to a covector whose Hamiltonian value recovers the printed formula. -/
theorem nativeHamiltonianPatch_at_native_momentum (p : M) (F : TR → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (tanExtChart (E := E) p).source)
    (hb : FibersBijective (chartAt E p).target (chartLagrangian p F))
    (hn : FibersRegular (chartAt E p).target (chartLagrangian p F))
    (z : TR) (hz : z.proj ∈ (chartAt E p).source) :
    nativeHamiltonianPatch p F hf hb hn (nativeFiberDerivative F z) =
      sameFiberPair (nativeFiberDerivative F z) z rfl - F z := by
  let w := nativeFiberDerivative F z
  have hw : w.proj ∈ (chartAt E p).source := hz
  rw [nativeHamiltonianPatch_actual_chart p F hf hb hn w hw]
  have hzT : z ∈ (tanExtChart (E := E) p).source := by
    rw [tanExtChart_source]
    exact hz
  have hc : tanExtChart p z ∈ tangentProduct (chartAt E p).target E := by
    rw [← tanExtChart_target p]
    exact (tanExtChart (E := E) p).map_source hzT
  have hL : cotExtChart p w = legendre (chartLagrangian p F) (tanExtChart p z) :=
    actual_native_fiber_derivative_coordinate p F hf z hz
  rw [hL,hamiltonianOn_value _ _ hb hc]
  have hV : chartLagrangian p F (tanExtChart p z) = F z :=
    congrArg F ((tanExtChart (E := E) p).left_inv hzT)
  have hPair := actual_pairing_in_the_same_native_charts p w z hw rfl
  rw [hL] at hPair
  rw [hV]
  change momentum (chartLagrangian p F) (tanExtChart p z) (tanExtChart p z).2 - F z =
    sameFiberPair w z rfl - F z
  exact congrArg (fun a : ℝ => a - F z) hPair.symm

#print axioms actual_pairing_in_the_same_native_charts
#print axioms nativeHamiltonianPatch_value
#print axioms nativeHamiltonianPatch_actual_chart
#print axioms nativeHamiltonianPatch_actual_smooth
#print axioms nativeHamiltonianPatch_at_native_momentum

end CannasHarness.Chapter20NativeHamiltonianPatch
