import CannasHarness.HW03ActualNativeCotangentEulerGenerator

/-! Cannas Homework 3(2): the true Euler field satisfies the original
negative tautological contraction in the same actual chart. The clock
scales the intrinsic tautological covector and the genuine signed
canonical chart coefficients, without rebuilding global legacy Form. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1750000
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
local notation "D" => Fiber E

/-- The original intrinsic covector, evaluated on a true tangent of
the actual cotangent manifold, has the printed fiber/base chart pairing. -/
theorem nativeEulerTautological_in_chart (a : M) (z : CR)
    (hz : z.proj ∈ (chartAt E a).source) (v : TangentSpace IC z) :
    nativeCotangentClockTautological z v =
      (cotExtChart a z).2 (mfderiv IC IP (cotExtChart a) z v).1 := by
  let e := chartAt E a
  let K : CR → Phase E := cotExtChart a
  let p := fun u : CR => u.proj
  let X := fun u : CR => (K u).1
  let b : E →L[ℝ] E := mfderiv IE IE e.symm (e z.proj)
  have hc : K z = (e z.proj,z.snd.comp b) :=
    (cotExt_apply a z).trans (cotChart_explicit a z hz)
  have hXz : X z = e z.proj := congrArg Prod.fst hc
  have hK : MDifferentiableAt IC IP K z :=
    (nativeEulerStretch_chart_smooth a hz).mdifferentiableAt (by simp)
  have hfst : MDifferentiableAt IP IE (fun w : Phase E => w.1) (K z) :=
    differentiableAt_fst.mdifferentiableAt
  have hX : MDifferentiableAt IC IE X z := hfst.comp z hK
  have hI : MDifferentiableAt IE IE e.symm (X z) := by
    rw [hXz]
    exact (mdifferentiable_chart (I := IE) a).mdifferentiableAt_symm (e.map_source hz)
  have hp : Continuous p :=
    FiberBundle.continuous_proj (Fiber E) (fun m : M => CotFiber (E := E) m)
  have he : p =ᶠ[𝓝 z] e.symm ∘ X := by
    filter_upwards [hp.continuousAt.tendsto.eventually ((chartAt E a).open_source.mem_nhds hz)] with u hu
    have hu' : X u = e u.proj :=
      congrArg Prod.fst ((cotExt_apply a u).trans (cotChart_explicit a u hu))
    change u.proj = e.symm (X u)
    rw [hu']; exact (e.left_inv hu).symm
  have heD : (mfderiv IE IE e.symm (X z) : E →L[ℝ] E) = b := mfderiv_congr_point hXz
  have hPD : (mfderiv IC IE p z : Phase E →L[ℝ] E) = b.comp (mfderiv IC IE X z) :=
    (he.mfderiv_eq.trans (mfderiv_comp z hI hX)).trans
      (congrArg (fun L : E →L[ℝ] E => L.comp (mfderiv IC IE X z)) heD)
  have hm : (mfderiv IP IE (fun w : Phase E => w.1) (K z) : Phase E →L[ℝ] E) =
      fderiv ℝ (fun w : Phase E => w.1) (K z) := mfderiv_eq_fderiv
  have hfst' : fderiv ℝ (fun w : Phase E => w.1) (K z) = ContinuousLinearMap.fst ℝ E D :=
    hasFDerivAt_fst.fderiv
  have hXD : (mfderiv IC IE X z : Phase E →L[ℝ] E) =
      (ContinuousLinearMap.fst ℝ E D).comp (mfderiv IC IP K z) :=
    (mfderiv_comp z hfst hK).trans
      (congrArg (fun L : Phase E →L[ℝ] E => L.comp (mfderiv IC IP K z)) (hm.trans hfst'))
  have hV : mfderiv IC IE p z v = b (mfderiv IC IP K z v).1 :=
    congrArg (fun L : Phase E →L[ℝ] E => L v)
      (hPD.trans (congrArg (fun L : Phase E →L[ℝ] E => b.comp L) hXD))
  have h₂ : (K z).2 = z.snd.comp b := congrArg Prod.snd hc
  change z.snd (mfderiv IC IE p z v) = (K z).2 (mfderiv IC IP K z v).1
  rw [h₂]
  exact congrArg (fun u : E => z.snd u) hV

/-- This is the sign of the author's Euler field: in true native
cotangent coordinates its contraction with the canonical form is
minus the actual intrinsic tautological covector. -/
theorem nativeCotangentEulerVector_contraction (a : M) (z : CR)
    (hz : z.proj ∈ (chartAt E a).source) (v : TangentSpace IC z) :
    bookCanonical (mfderiv IC IP (cotExtChart a) z (nativeCotangentEulerVector z))
      (mfderiv IC IP (cotExtChart a) z v) = -nativeCotangentClockTautological z v := by
  rw [nativeCotangentEulerVector_in_chart a z hz,nativeEulerTautological_in_chart a z hz]
  change (mfderiv IC IP (cotExtChart a) z v).2 0 -
    (cotExtChart a z).2 (mfderiv IC IP (cotExtChart a) z v).1 =
    -(cotExtChart a z).2 (mfderiv IC IP (cotExtChart a) z v).1
  simp only [map_zero,zero_sub]

theorem nativeEulerStretch_alpha_scale (t : ℝ) (z : CR) :
    (nativeCotangentClockTautological (nativeEulerStretch t z)).comp
      (mfderiv IC IC (nativeEulerStretch t) z) =
      Real.exp t • nativeCotangentClockTautological z := by
  let T : CR → CR := nativeEulerStretch t
  let p := fun u : CR => u.proj
  let q : D := z.snd
  have hp : ContMDiff IC IE ∞ p := Bundle.contMDiff_proj (fun x : M => CotFiber (E := E) x)
  have hT : MDifferentiableAt IC IC T z :=
    ((nativeEulerStretch_space_smooth t) z).mdifferentiableAt (by simp)
  have hp' : MDifferentiableAt IC IE p (T z) := (hp (T z)).mdifferentiableAt (by simp)
  have he : p ∘ T = p := rfl
  have hD : (mfderiv IC IE p (T z)).comp (mfderiv IC IC T z) = mfderiv IC IE p z :=
    (mfderiv_comp z hp' hT).symm.trans (mfderiv_congr he)
  ext v
  have hV : mfderiv IC IE p (T z) (mfderiv IC IC T z v) = mfderiv IC IE p z v :=
    congrArg (fun L : Phase E →L[ℝ] E => L v) hD
  change (Real.exp t • q) (mfderiv IC IE p (T z) (mfderiv IC IC T z v)) =
    Real.exp t • q (mfderiv IC IE p z v)
  exact (congrArg (fun x : E => (Real.exp t • q) x) hV).trans rfl

def eulerStretchCoordinateLinear (t : ℝ) : Phase E →L[ℝ] Phase E :=
  (ContinuousLinearMap.fst ℝ E D).prod (Real.exp t • ContinuousLinearMap.snd ℝ E D)

/-- Differentiate the real chart identity on its genuine open germ,
with the native differentials at the source and stretched target. -/
theorem nativeEulerStretch_actual_spatial_derivative (t : ℝ) (a : M) (z : CR)
    (hz : z.proj ∈ (chartAt E a).source) :
    (mfderiv IC IP (cotExtChart a) (nativeEulerStretch t z)).comp (mfderiv IC IC (nativeEulerStretch t) z) =
      (eulerStretchCoordinateLinear t).comp (mfderiv IC IP (cotExtChart a) z) := by
  let K : CR → Phase E := cotExtChart a
  let T : CR → CR := nativeEulerStretch t
  let L : Phase E →L[ℝ] Phase E := eulerStretchCoordinateLinear t
  have hK : MDifferentiableAt IC IP K z :=
    (nativeEulerStretch_chart_smooth a hz).mdifferentiableAt (by simp)
  have hz' : (T z).proj ∈ (chartAt E a).source := hz
  have hKT : MDifferentiableAt IC IP K (T z) :=
    (nativeEulerStretch_chart_smooth a hz').mdifferentiableAt (by simp)
  have hT : MDifferentiableAt IC IC T z :=
    ((nativeEulerStretch_space_smooth t) z).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt IP IP L (K z) := L.differentiableAt.mdifferentiableAt
  have hp : Continuous (fun u : CR => u.proj) :=
    FiberBundle.continuous_proj (Fiber E) (fun m : M => CotFiber (E := E) m)
  have hg : K ∘ T =ᶠ[𝓝 z] (fun w : Phase E => L w) ∘ K := by
    filter_upwards [hp.continuousAt.tendsto.eventually ((chartAt E a).open_source.mem_nhds hz)] with u hu
    exact nativeEulerStretch_in_chart t a u hu
  have hEq : (mfderiv IC IP (K ∘ T) z : Phase E →L[ℝ] Phase E) =
      mfderiv IC IP ((fun w : Phase E => L w) ∘ K) z := hg.mfderiv_eq
  have hm : (mfderiv IP IP L (K z) : Phase E →L[ℝ] Phase E) = fderiv ℝ L (K z) :=
    mfderiv_eq_fderiv
  have hd : (mfderiv IP IP L (K z) : Phase E →L[ℝ] Phase E) = L :=
    hm.trans L.hasFDerivAt.fderiv
  exact (mfderiv_comp z hKT hT).symm.trans
    (hEq.trans ((mfderiv_comp z hL hK).trans
      (congrArg (fun J : Phase E →L[ℝ] Phase E => J.comp (mfderiv IC IP K z)) hd)))

theorem nativeEulerStretch_canonical_scale_in_chart (t : ℝ) (a : M) (z : CR)
    (hz : z.proj ∈ (chartAt E a).source) (u v : TangentSpace IC z) :
    bookCanonical
        (mfderiv IC IP (cotExtChart a) (nativeEulerStretch t z)
          (mfderiv IC IC (nativeEulerStretch t) z u))
        (mfderiv IC IP (cotExtChart a) (nativeEulerStretch t z)
          (mfderiv IC IC (nativeEulerStretch t) z v)) =
      Real.exp t * bookCanonical (mfderiv IC IP (cotExtChart a) z u)
        (mfderiv IC IP (cotExtChart a) z v) := by
  let K : CR → Phase E := cotExtChart a
  let T : CR → CR := nativeEulerStretch t
  let L : Phase E →L[ℝ] Phase E := eulerStretchCoordinateLinear t
  have hD := nativeEulerStretch_actual_spatial_derivative t a z hz
  have hV (w : Phase E) : mfderiv IC IP K (T z) (mfderiv IC IC T z w) =
      L (mfderiv IC IP K z w) :=
    congrArg (fun J : Phase E →L[ℝ] Phase E => J w) hD
  let U := mfderiv IC IP K z u
  let V := mfderiv IC IP K z v
  change bookCanonical (mfderiv IC IP K (T z) (mfderiv IC IC T z u))
      (mfderiv IC IP K (T z) (mfderiv IC IC T z v)) =
    Real.exp t * bookCanonical U V
  rw [hV u,hV v]
  change Real.exp t * V.2 U.1 - Real.exp t * U.2 V.1 =
    Real.exp t * (V.2 U.1 - U.2 V.1)
  exact (mul_sub _ _ _).symm

#print axioms nativeEulerTautological_in_chart
#print axioms nativeCotangentEulerVector_contraction
#print axioms nativeEulerStretch_alpha_scale
#print axioms nativeEulerStretch_actual_spatial_derivative
#print axioms nativeEulerStretch_canonical_scale_in_chart
end CannasHarness.Smooth.HW03ActualCotangentEuler
