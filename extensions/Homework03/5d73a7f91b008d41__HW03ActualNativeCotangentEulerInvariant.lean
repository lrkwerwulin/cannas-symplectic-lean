import CannasHarness.HW03ActualNativeCotangentAlphaChartNaturality

/-! Cannas Homework 3(3), genuine infinitesimal invariance: from
the exact native chartwise exterior identity and genuine inverse
derivatives, the actual Euler vector is transported by every
tautological-preserving diffeomorphism of the original cotangent
bundle. This does not yet make any finite-time scaling assertion. -/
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

local notation "CR" => NativeCot (E := E) (M := M)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,Fiber E)
local notation "IP" => 𝓘(ℝ,Phase E)
local notation "P" => Phase E
local notation "DF" => (CR ≃ₘ⟮IC,IC⟯ CR)

theorem eulerNativeCotangentChart_derivative_right_at_source (a : M) (z : CR)
    (hz : z.proj ∈ (chartAt E a).source) (u : P) :
    mfderiv IC IP (cotExtChart a) z (mfderiv IP IC (cotExtChart a).symm (cotExtChart a z) u) = u := by
  let K := cotExtChart (E := E) a
  have hs : z ∈ K.source := nativeEulerStretch_chart_source a hz
  have hw : K z ∈ K.target := K.map_source hs
  have hk : (mfderiv IC IP K (K.symm (K z)) : P →L[ℝ] P) = mfderiv IC IP K z :=
    mfderiv_congr_point (K.left_inv hs)
  exact (congrArg (fun L : P →L[ℝ] P => L (mfderiv IP IC K.symm (K z) u)) hk).symm.trans
    (eulerNativeCotangentChart_derivative_right a hw u)

/-- The right inverse is the true differential of the same native
diffeomorphism's inverse at the actual image point. -/
theorem nativeEulerDiffeomorph_derivative_inverse (G : DF) (z : CR)
    (w : TangentSpace IC (G z)) :
    mfderiv IC IC G z (mfderiv IC IC G.symm (G z) w) = w := by
  let y := G z
  have hJ : MDifferentiableAt IC IC G.symm y :=
    (G.symm.contMDiff y).mdifferentiableAt (by simp)
  have hG : MDifferentiableAt IC IC G (G.symm y) :=
    (G.contMDiff (G.symm y)).mdifferentiableAt (by simp)
  have he : (fun x : CR => G (G.symm x)) = id := funext G.apply_symm_apply
  have hI : (mfderiv IC IC id y : P →L[ℝ] P) = ContinuousLinearMap.id ℝ P := mfderiv_id
  have hD : (mfderiv IC IC (G ∘ G.symm) y : P →L[ℝ] P) =
      (mfderiv IC IC G (G.symm y)).comp (mfderiv IC IC G.symm y) := mfderiv_comp y hG hJ
  have heD : (mfderiv IC IC (G ∘ G.symm) y : P →L[ℝ] P) = mfderiv IC IC id y :=
    mfderiv_congr he
  have hZ : (mfderiv IC IC G (G.symm y) : P →L[ℝ] P) = mfderiv IC IC G z :=
    mfderiv_congr_point (G.symm_apply_apply z)
  have H := (congrArg (fun L : P →L[ℝ] P => L.comp (mfderiv IC IC G.symm y)) hZ).symm.trans
    (hD.symm.trans (heD.trans hI))
  exact congrArg (fun L : P →L[ℝ] P => L w) H

/-- In the exact finite-dimensional book scope, the true derivative
preserves the actual Euler field. Testing an arbitrary true target
phase tangent uses the source point supplied by both exact inverse
derivatives, not an assumed surjectivity of their coordinate codes. -/
theorem nativeCotangentEuler_preserved_of_alpha [FiniteDimensional ℝ E]
    (G : DF) (hα : NativeEulerPreservesTautological G) (z : CR) :
    mfderiv IC IC G z (nativeCotangentEulerVector z) =
      nativeCotangentEulerVector (G z) := by
  let a : M := z.proj
  let b : M := (G z).proj
  let K := cotExtChart (E := E) a
  let L := cotExtChart (E := E) b
  let Az : P →L[ℝ] P := mfderiv IC IP K z
  let Bz : P →L[ℝ] P := mfderiv IC IP L (G z)
  let Dg : P →L[ℝ] P := mfderiv IC IC G z
  let X : P := nativeCotangentEulerVector z
  let Y : P := nativeCotangentEulerVector (G z)
  have ha : z.proj ∈ (chartAt E a).source := mem_chart_source E z.proj
  have hb : (G z).proj ∈ (chartAt E b).source := mem_chart_source E (G z).proj
  have hModel : Bz (Dg X) = Bz Y := by
    apply eulerModelCanonical_left_faithful
    intro w
    let W : P := mfderiv IP IC L.symm (L (G z)) w
    let U : P := mfderiv IC IC G.symm (G z) W
    have h_W : Bz W = w := eulerNativeCotangentChart_derivative_right_at_source b (G z) hb w
    have h_U : Dg U = W := nativeEulerDiffeomorph_derivative_inverse G z W
    have hω : bookCanonical (Bz (Dg X)) (Bz (Dg U)) = bookCanonical (Az X) (Az U) :=
      nativeEulerCanonical_preserved_of_alpha G hα a b z ha hb X U
    have hcα : nativeCotangentClockTautological (G z) (Dg U) = nativeCotangentClockTautological z U :=
      congrArg (fun J : P →L[ℝ] ℝ => J U) (hα z)
    rw [h_U] at hcα hω
    calc
      bookCanonical (Bz (Dg X)) w = bookCanonical (Bz (Dg X)) (Bz W) := by rw [h_W]
      _ = bookCanonical (Az X) (Az U) := hω
      _ = -nativeCotangentClockTautological z U :=
        nativeCotangentEulerVector_contraction a z ha U
      _ = -nativeCotangentClockTautological (G z) W := congrArg Neg.neg hcα.symm
      _ = bookCanonical (Bz Y) (Bz W) :=
        (nativeCotangentEulerVector_contraction b (G z) hb W).symm
      _ = bookCanonical (Bz Y) w := by rw [h_W]
  let Li : P →L[ℝ] P := mfderiv IP IC L.symm (L (G z))
  have hLeft (u : P) : Li (Bz u) = u :=
    eulerNativeCotangentChart_derivative_left b (G z) hb u
  exact (hLeft (Dg X)).symm.trans ((congrArg Li hModel).trans (hLeft Y))

#print axioms eulerNativeCotangentChart_derivative_right_at_source
#print axioms nativeEulerDiffeomorph_derivative_inverse
#print axioms nativeCotangentEuler_preserved_of_alpha
end CannasHarness.Smooth.HW03ActualCotangentEuler
