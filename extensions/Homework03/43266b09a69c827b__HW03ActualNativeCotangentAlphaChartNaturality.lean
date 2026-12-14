import CannasHarness.HW03ActualCotangentAlphaExteriorModel
import CannasHarness.HW03ActualNativeCotangentEulerPairing

/-! Cannas Homework 3(3), first native step. A genuine diffeomorphism
of the same cotangent total space that preserves the actual
tautological covector also preserves the original signed canonical
chart pairing, by taking the true exterior derivative in genuine
source and target chart germs. No legacy Form declaration is assumed. -/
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
local notation "IP" => 𝓘(ℝ,Phase E)
local notation "P" => Phase E
local notation "DF" => (CR ≃ₘ⟮IC,IC⟯ CR)

theorem eulerNativeCotangentChart_source_iff (a : M) (z : CR) :
    z ∈ (cotExtChart (E := E) a).source ↔ z.proj ∈ (chartAt E a).source := by
  rw [cotExt_toPartialEquiv]
  change z ∈ (cotChart a).source ↔ _
  simp only [cotChart_source,Set.mem_preimage]

theorem eulerNativeCotangentChart_open_target (a : M) :
    IsOpen (cotExtChart (E := E) a).target := by
  rw [cotExt_toPartialEquiv]
  exact (cotChart (E := E) a).open_target

theorem eulerNativeCotangentChart_inverse_contMDiffAt (a : M) {y : P}
    (hy : y ∈ (cotExtChart (E := E) a).target) :
    ContMDiffAt IP IC ∞ (cotExtChart a).symm y :=
  ((contMDiffOn_extChartAt_symm (I := IC) (n := ∞) (zeroCot (E := E) a))
    y hy).contMDiffAt ((eulerNativeCotangentChart_open_target (E := E) a).mem_nhds hy)

theorem eulerNativeCotangentChart_derivative_right (a : M) {y : P}
    (hy : y ∈ (cotExtChart (E := E) a).target) (u : P) :
    mfderiv IC IP (cotExtChart a) ((cotExtChart a).symm y)
      (mfderiv IP IC (cotExtChart a).symm y u) = u := by
  let K := cotExtChart (E := E) a
  have hS : (K.symm y).proj ∈ (chartAt E a).source :=
    (eulerNativeCotangentChart_source_iff a (K.symm y)).mp (K.map_target hy)
  have hK : MDifferentiableAt IC IP K (K.symm y) :=
    (nativeEulerStretch_chart_smooth a hS).mdifferentiableAt (by simp)
  have hJ : MDifferentiableAt IP IC K.symm y :=
    (eulerNativeCotangentChart_inverse_contMDiffAt a hy).mdifferentiableAt (by simp)
  have he : (fun u : P => K (K.symm u)) =ᶠ[𝓝 y] id := by
    filter_upwards [(eulerNativeCotangentChart_open_target (E := E) a).mem_nhds hy] with q hq
    exact K.right_inv hq
  have hD : (mfderiv IP IP (K ∘ K.symm) y : P →L[ℝ] P) =
      (mfderiv IC IP K (K.symm y)).comp (mfderiv IP IC K.symm y) :=
    mfderiv_comp y hK hJ
  have hE : (mfderiv IP IP (K ∘ K.symm) y : P →L[ℝ] P) = mfderiv IP IP id y := he.mfderiv_eq
  have hI : (mfderiv IP IP id y : P →L[ℝ] P) = ContinuousLinearMap.id ℝ P := mfderiv_id
  exact congrArg (fun L : P →L[ℝ] P => L u) (hD.symm.trans (hE.trans hI))

theorem eulerNativeCotangentChart_derivative_left (a : M) (z : CR)
    (hz : z.proj ∈ (chartAt E a).source) (v : TangentSpace IC z) :
    mfderiv IP IC (cotExtChart a).symm (cotExtChart a z)
      (mfderiv IC IP (cotExtChart a) z v) = v := by
  let K := cotExtChart (E := E) a
  have hz' : z ∈ K.source := nativeEulerStretch_chart_source a hz
  have hw : K z ∈ K.target := K.map_source hz'
  have hK : MDifferentiableAt IC IP K z :=
    (nativeEulerStretch_chart_smooth a hz).mdifferentiableAt (by simp)
  have hJ : MDifferentiableAt IP IC K.symm (K z) :=
    (eulerNativeCotangentChart_inverse_contMDiffAt a hw).mdifferentiableAt (by simp)
  have hp : Continuous (fun u : CR => u.proj) :=
    FiberBundle.continuous_proj (Fiber E) (fun m : M => CotFiber (E := E) m)
  have he : (fun u : CR => K.symm (K u)) =ᶠ[𝓝 z] id :=
    (hp.continuousAt.tendsto.eventually ((chartAt E a).open_source.mem_nhds hz)).mono
      (fun _ hu => K.left_inv (nativeEulerStretch_chart_source a hu))
  have hD : (mfderiv IC IC (K.symm ∘ K) z : P →L[ℝ] P) =
      (mfderiv IP IC K.symm (K z)).comp (mfderiv IC IP K z) :=
    mfderiv_comp z hJ hK
  have hE : (mfderiv IC IC (K.symm ∘ K) z : P →L[ℝ] P) = mfderiv IC IC id z := he.mfderiv_eq
  have hI : (mfderiv IC IC id z : P →L[ℝ] P) = ContinuousLinearMap.id ℝ P := mfderiv_id
  exact congrArg (fun L : P →L[ℝ] P => L v) (hD.symm.trans (hE.trans hI))

/-- Preserving the actual intrinsic alpha, as a pointwise equality
of genuine native tangent pullbacks. No symplectic premises enter. -/
def NativeEulerPreservesTautological (G : DF) : Prop :=
  ∀ z : CR, (nativeCotangentClockTautological (G z)).comp (mfderiv IC IC G z) =
    nativeCotangentClockTautological z

def nativeEulerActualChartConjugate (G : DF) (a b : M) : P → P :=
  cotExtChart b ∘ G ∘ (cotExtChart a).symm

theorem nativeEulerActualChartConjugate_smooth (G : DF) (a b : M) {y : P}
    (hy : y ∈ (cotExtChart (E := E) a).target)
    (hb : (G ((cotExtChart a).symm y)).proj ∈ (chartAt E b).source) :
    ContDiffAt ℝ ∞ (nativeEulerActualChartConjugate G a b) y := by
  have hJ := eulerNativeCotangentChart_inverse_contMDiffAt a hy
  have hG := G.contMDiff ((cotExtChart a).symm y)
  have hb' := nativeEulerStretch_chart_smooth b hb
  exact (hb'.comp y (hG.comp y hJ)).contDiffAt

theorem nativeEulerActualChartConjugate_derivative (G : DF) (a b : M) {y : P}
    (hy : y ∈ (cotExtChart (E := E) a).target)
    (hb : (G ((cotExtChart a).symm y)).proj ∈ (chartAt E b).source) :
    fderiv ℝ (nativeEulerActualChartConjugate G a b) y =
      (mfderiv IC IP (cotExtChart b) (G ((cotExtChart a).symm y))).comp
        ((mfderiv IC IC G ((cotExtChart a).symm y)).comp
          (mfderiv IP IC (cotExtChart a).symm y)) := by
  let J : P → CR := (cotExtChart a).symm
  let K : CR → P := cotExtChart b
  let x := J y
  have hJ : MDifferentiableAt IP IC J y :=
    (eulerNativeCotangentChart_inverse_contMDiffAt a hy).mdifferentiableAt (by simp)
  have hG : MDifferentiableAt IC IC G x := (G.contMDiff x).mdifferentiableAt (by simp)
  have hK : MDifferentiableAt IC IP K (G x) :=
    (nativeEulerStretch_chart_smooth b hb).mdifferentiableAt (by simp)
  have hM : (mfderiv IP IP (K ∘ G ∘ J) y : P →L[ℝ] P) = fderiv ℝ (K ∘ G ∘ J) y :=
    mfderiv_eq_fderiv
  have hD : (mfderiv IP IC (G ∘ J) y : P →L[ℝ] P) =
      (mfderiv IC IC G x).comp (mfderiv IP IC J y) := mfderiv_comp y hG hJ
  exact hM.symm.trans ((mfderiv_comp y hK (hG.comp y hJ)).trans
    (congrArg (fun L : P →L[ℝ] P => (mfderiv IC IP K (G x)).comp L) hD))

/-- The chart pullback germ is genuinely tautological; the equality
is obtained from the native covector on the two real chart tangent
derivatives and from the true inverse derivative of the source chart. -/
theorem nativeEulerActualChartConjugate_alpha_germ (G : DF) (hα : NativeEulerPreservesTautological G)
    (a b : M) (z : CR) (ha : z.proj ∈ (chartAt E a).source)
    (hb : (G z).proj ∈ (chartAt E b).source) :
    ∀ᶠ y in 𝓝 (cotExtChart a z), ∀ u : P,
      eulerModelTautologicalPullback (nativeEulerActualChartConjugate G a b) y u =
        eulerModelTautological y u := by
  let K := cotExtChart (E := E) a
  let J : P → CR := K.symm
  let w := K z
  have hs : z ∈ K.source := nativeEulerStretch_chart_source a ha
  have hw : w ∈ K.target := K.map_source hs
  have hJz : J w = z := K.left_inv hs
  have hJ : ContinuousAt J w := (eulerNativeCotangentChart_inverse_contMDiffAt a hw).continuousAt
  have hp : Continuous (fun u : CR => u.proj) :=
    FiberBundle.continuous_proj (Fiber E) (fun m : M => CotFiber (E := E) m)
  have hComp : ContinuousAt (fun y : P => (G (J y)).proj) w :=
    hp.continuousAt.comp (G.continuous.continuousAt.comp hJ)
  have hW : (G (J w)).proj ∈ (chartAt E b).source := by rw [hJz]; exact hb
  filter_upwards [(eulerNativeCotangentChart_open_target (E := E) a).mem_nhds hw,
    hComp.tendsto.eventually ((chartAt E b).open_source.mem_nhds hW)] with y hy hyb
  intro v
  let x : CR := J y
  let u : TangentSpace IC x := mfderiv IP IC J y v
  have hyb' : (G x).proj ∈ (chartAt E b).source := hyb
  have hxa : x.proj ∈ (chartAt E a).source :=
    (eulerNativeCotangentChart_source_iff a x).mp (K.map_target hy)
  have hY : K x = y := K.right_inv hy
  have he : (fderiv ℝ (nativeEulerActualChartConjugate G a b) y) v =
      mfderiv IC IP (cotExtChart b) (G x) (mfderiv IC IC G x u) :=
    congrArg (fun L : P →L[ℝ] P => L v)
      (nativeEulerActualChartConjugate_derivative G a b hy hyb')
  have hR : mfderiv IC IP K x u = v := eulerNativeCotangentChart_derivative_right a hy v
  have hA : nativeCotangentClockTautological (G x) (mfderiv IC IC G x u) =
      nativeCotangentClockTautological x u :=
    congrArg (fun L : P →L[ℝ] ℝ => L u) (hα x)
  change (cotExtChart b (G x)).2 (fderiv ℝ (nativeEulerActualChartConjugate G a b) y v).1 = y.2 v.1
  rw [he,← nativeEulerTautological_in_chart b (G x) hyb', hA]
  have hC := nativeEulerTautological_in_chart a x hxa u
  change nativeCotangentClockTautological x u = y.2 v.1
  exact hC.trans (by rw [hR,hY])

/-- Both chart derivatives in the result are actual native ones.
Canonical preservation is derived solely from intrinsic alpha preservation. -/
theorem nativeEulerCanonical_preserved_of_alpha (G : DF) (hα : NativeEulerPreservesTautological G)
    (a b : M) (z : CR) (ha : z.proj ∈ (chartAt E a).source)
    (hb : (G z).proj ∈ (chartAt E b).source) (u v : TangentSpace IC z) :
    bookCanonical
       (mfderiv IC IP (cotExtChart b) (G z) (mfderiv IC IC G z u))
       (mfderiv IC IP (cotExtChart b) (G z) (mfderiv IC IC G z v)) =
      bookCanonical (mfderiv IC IP (cotExtChart a) z u)
        (mfderiv IC IP (cotExtChart a) z v) := by
  let K := cotExtChart (E := E) a
  let L : CR → P := cotExtChart b
  let J : P → CR := K.symm
  let w := K z
  let F := nativeEulerActualChartConjugate G a b
  have hs : z ∈ K.source := nativeEulerStretch_chart_source a ha
  have hw : w ∈ K.target := K.map_source hs
  have hJz : J w = z := K.left_inv hs
  have hY : (G (J w)).proj ∈ (chartAt E b).source := by rw [hJz]; exact hb
  have hF : ContDiffAt ℝ ∞ F w := nativeEulerActualChartConjugate_smooth G a b hw hY
  have hC := eulerModelCanonical_of_tautological_germ hF
    (nativeEulerActualChartConjugate_alpha_germ G hα a b z ha hb)
    (mfderiv IC IP K z u) (mfderiv IC IP K z v)
  have hDb : (mfderiv IC IP L (G (J w)) : P →L[ℝ] P) = mfderiv IC IP L (G z) :=
    mfderiv_congr_point (congrArg G hJz)
  have hDG : (mfderiv IC IC G (J w) : P →L[ℝ] P) = mfderiv IC IC G z :=
    mfderiv_congr_point hJz
  have hV (x : P) : fderiv ℝ F w (mfderiv IC IP K z x) =
      mfderiv IC IP L (G z) (mfderiv IC IC G z x) := by
    have hD := congrArg (fun R : P →L[ℝ] P => R (mfderiv IC IP K z x))
      (nativeEulerActualChartConjugate_derivative G a b hw hY)
    change fderiv ℝ F w (mfderiv IC IP K z x) =
      mfderiv IC IP L (G (J w)) (mfderiv IC IC G (J w)
        (mfderiv IP IC J w (mfderiv IC IP K z x))) at hD
    have hLeft : mfderiv IP IC J w (mfderiv IC IP K z x) = x :=
      eulerNativeCotangentChart_derivative_left a z ha x
    rw [hLeft,hDG,hDb] at hD
    exact hD
  rw [hV u,hV v] at hC
  exact hC

#print axioms eulerNativeCotangentChart_derivative_right
#print axioms eulerNativeCotangentChart_derivative_left
#print axioms nativeEulerActualChartConjugate_derivative
#print axioms nativeEulerActualChartConjugate_alpha_germ
#print axioms nativeEulerCanonical_preserved_of_alpha
end CannasHarness.Smooth.HW03ActualCotangentEuler
