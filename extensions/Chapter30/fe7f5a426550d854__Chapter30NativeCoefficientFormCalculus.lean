import CannasHarness.CodexAIGCChapter01Manifold

/-! Native alternating forms with a real Banach-valued coefficient
space, using the same actual charts and continuous alternating
maps as the original real forms. The coefficient map commutes
with native pullback and genuine coordinate differentiation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch30BookCircle

variable {E F W V M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

abbrev NativeCoeffForm (E M W : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace M] [ChartedSpace E M] (k : ℕ) :=
  (p : M) → TangentSpace 𝓘(ℝ,E) p [⋀^Fin k]→L[ℝ] W

def nativeCoeffPullback {k : ℕ} (f : M→N) (A : NativeCoeffForm F N W k) :
    NativeCoeffForm E M W k :=
  fun p => (A (f p)).compContinuousLinearMap (mfderiv IE IF f p)

def nativeCoeffInChart {k : ℕ} (A : NativeCoeffForm E M W k) (p : M) :
    E→ E [⋀^Fin k]→L[ℝ] W :=
  nativeCoeffPullback (chartAt E p).symm A

def nativeCoeffIsSmooth {k : ℕ} (A : NativeCoeffForm E M W k) : Prop :=
  ∀ p : M, ContDiffOn ℝ ∞ (nativeCoeffInChart A p) (chartAt E p).target

def nativeCoeffExterior {k : ℕ} (A : NativeCoeffForm E M W k) :
    NativeCoeffForm E M W (k+1) :=
  fun p =>
    let c := chartAt E p
    (extDerivWithin (nativeCoeffInChart A p) c.target (c p)).compContinuousLinearMap
      (mfderiv IE IE c p)

def nativeCoeffMap {k : ℕ} (L : W→L[ℝ] V) (A : NativeCoeffForm E M W k) :
    NativeCoeffForm E M V k := fun p => L.compContinuousAlternatingMap (A p)

theorem native_coeff_map_pullback {k : ℕ} (L : W→L[ℝ] V) (f : M→N)
    (A : NativeCoeffForm F N W k) :
    nativeCoeffMap L (nativeCoeffPullback (E:=E) f A)=
      nativeCoeffPullback f (nativeCoeffMap L A) := by
  funext p
  ext v
  rfl

theorem native_coeff_map_inChart {k : ℕ} (L : W→L[ℝ] V) (A : NativeCoeffForm E M W k) (p : M) :
    nativeCoeffInChart (nativeCoeffMap L A) p =
      fun y => L.compContinuousAlternatingMap (nativeCoeffInChart A p y) := by
  funext y
  ext v
  rfl

theorem native_coeff_map_smooth {k : ℕ} (L : W→L[ℝ] V) (A : NativeCoeffForm E M W k)
    (hA : nativeCoeffIsSmooth A) : nativeCoeffIsSmooth (nativeCoeffMap L A) := by
  intro p
  rw [native_coeff_map_inChart]
  let T := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E W V (Fin k) L
  exact T.contDiff.comp_contDiffOn (hA p)

/-- Genuine within exterior differentiation commutes with the
actual continuous linear coefficient map by the Fréchet chain
rule and the full alternating sum. -/
theorem native_coeff_map_extDerivWithin {k : ℕ} (L : W→L[ℝ] V)
    (A : E→E [⋀^Fin k]→L[ℝ] W) {U : Set E} {y : E}
    (hU : UniqueDiffWithinAt ℝ U y) (hA : DifferentiableWithinAt ℝ A U y) :
    extDerivWithin (fun z => L.compContinuousAlternatingMap (A z)) U y=
      L.compContinuousAlternatingMap (extDerivWithin A U y) := by
  let T := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E W V (Fin k) L
  let D : E→L[ℝ] (E [⋀^Fin k]→L[ℝ] W) := fderivWithin ℝ A U y
  have hD : fderivWithin ℝ (fun z => L.compContinuousAlternatingMap (A z)) U y=T.comp D :=
    (T.hasFDerivAt.comp_hasFDerivWithinAt y hA.hasFDerivWithinAt).fderivWithin hU
  unfold extDerivWithin
  rw [hD]
  apply ContinuousAlternatingMap.ext
  intro w
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  change (∑ i : Fin (k+1), (-1 : ℤ)^(i:ℕ) • L (D (w i) (Fin.removeNth i w)))=
    L (ContinuousAlternatingMap.alternatizeUncurryFin D w)
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  simp

theorem native_coeff_map_exterior {k : ℕ} (L : W→L[ℝ] V)
    (A : NativeCoeffForm E M W k) (hA : nativeCoeffIsSmooth A) :
    nativeCoeffExterior (nativeCoeffMap L A)=nativeCoeffMap L (nativeCoeffExterior A) := by
  funext p
  let c := chartAt E p
  let D : E→L[ℝ] E := mfderiv IE IE c p
  have hy : c p∈c.target := c.map_source (mem_chart_source E p)
  have hD := native_coeff_map_extDerivWithin L (nativeCoeffInChart A p)
    (c.open_target.uniqueDiffOn _ hy) ((hA p _ hy).differentiableWithinAt (by simp))
  change (extDerivWithin (nativeCoeffInChart (nativeCoeffMap L A) p) c.target (c p)).compContinuousLinearMap D=
    L.compContinuousAlternatingMap ((extDerivWithin (nativeCoeffInChart A p) c.target (c p)).compContinuousLinearMap D)
  rw [native_coeff_map_inChart,hD]
  ext v
  rfl

theorem native_coeff_map_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k : ℕ} (L : W→L[ℝ] V) (K : V→L[ℝ] X) (A : NativeCoeffForm E M W k) :
    nativeCoeffMap K (nativeCoeffMap L A)=nativeCoeffMap (K.comp L) A := by
  funext p
  ext v
  rfl

#print axioms native_coeff_map_pullback
#print axioms native_coeff_map_inChart
#print axioms native_coeff_map_smooth
#print axioms native_coeff_map_extDerivWithin
#print axioms native_coeff_map_exterior
#print axioms native_coeff_map_comp
end CannasHarness.Smooth.Ch30BookCircle
