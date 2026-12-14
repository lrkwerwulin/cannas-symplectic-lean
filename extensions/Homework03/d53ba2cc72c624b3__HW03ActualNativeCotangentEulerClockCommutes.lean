import CannasHarness.HW03ActualNativeCotangentEulerPathUniqueness
import CannasHarness.HW03ActualNativeCotangentEulerInvariant
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Cannas HW3(3), the finite-time step. A tautological-preserving
native cotangent diffeomorphism intertwines the actual Euler clock
at every real time. Consequently it commutes with every positive
fiber scalar. No nonpositive scalar or full lift converse is claimed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle ContinuousLinearMap TopologicalSpace
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.HW03ActualCotangentEuler

open CannasHarness.Chapter20NativeCotangentExtChartOverlap
open CannasHarness.Smooth.Ch18ActualCotangentLift

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "CR" => NativeCot (E := E) (M := M)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,Fiber E)
local notation "DF" => (CR ≃ₘ⟮IC,IC⟯ CR)
local notation "P" => Phase E
local notation "D" => Fiber E

/-- The actual pushed-forward path satisfies the very same intrinsic
Euler ODE at its true image point, by the real-time chain rule. -/
theorem nativeEulerStretch_pushed_path_velocity [FiniteDimensional ℝ E]
    (G : DF) (hα : NativeEulerPreservesTautological G) (z : CR) (t : ℝ) :
    mfderiv IR IC (fun s : ℝ => G (nativeEulerStretch s z)) t (1 : ℝ) =
      nativeCotangentEulerVector (G (nativeEulerStretch t z)) := by
  let q : ℝ → CR := fun s => nativeEulerStretch s z
  have hq : MDifferentiableAt IR IC q t :=
    ((nativeEulerStretch_time_smooth z) t).mdifferentiableAt (by simp)
  have hG : MDifferentiableAt IC IC G (q t) :=
    (G.contMDiff (q t)).mdifferentiableAt (by simp)
  have hD : (mfderiv IR IC (G ∘ q) t : ℝ →L[ℝ] P) =
      (mfderiv IC IC G (q t)).comp (mfderiv IR IC q t) := mfderiv_comp t hG hq
  calc
    _ = mfderiv IC IC G (q t) (mfderiv IR IC q t (1 : ℝ)) :=
      congrArg (fun L : ℝ →L[ℝ] P => L 1) hD
    _ = mfderiv IC IC G (q t) (nativeCotangentEulerVector (q t)) :=
      congrArg (fun v : P => mfderiv IC IC G (q t) v) (nativeEulerStretch_velocity z t)
    _ = _ := nativeCotangentEuler_preserved_of_alpha G hα (q t)

theorem nativeEulerStretch_commutes_of_alpha [FiniteDimensional ℝ E]
    (G : DF) (hα : NativeEulerPreservesTautological G) (z : CR) (t : ℝ) :
    G (nativeEulerStretch t z) = nativeEulerStretch t (G z) := by
  let p : ℝ → CR := fun s => G (nativeEulerStretch s z)
  have hp : ContMDiff IR IC ∞ p := G.contMDiff.comp (nativeEulerStretch_time_smooth z)
  have hV (s : ℝ) : mfderiv IR IC p s (1 : ℝ) = nativeCotangentEulerVector (p s) :=
    nativeEulerStretch_pushed_path_velocity G hα z s
  have h := nativeEulerPath_unique_all_time p hp hV t
  change G (nativeEulerStretch t z) = nativeEulerStretch t (G (nativeEulerStretch 0 z)) at h
  rw [nativeEulerStretch_zero] at h
  exact h

/-- The ordinary fiberwise scalar expression on the actual native
cotangent carrier. The commutation result below uses only \(r>0\). -/
def nativeEulerFiberScale (r : ℝ) (z : CR) : CR :=
  let p : D := z.snd
  ⟨z.proj,r • p⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeEulerFiberScale_eq_stretch_log (r : ℝ) (hr : 0 < r) (z : CR) :
    nativeEulerFiberScale r z = nativeEulerStretch (Real.log r) z := by
  let p : D := z.snd
  have h : r • p = Real.exp (Real.log r) • p := by rw [Real.exp_log hr]
  exact congrArg (fun v : D => (⟨z.proj,v⟩ : CR)) h

theorem nativeEulerFiberScale_commutes_positive [FiniteDimensional ℝ E]
    (G : DF) (hα : NativeEulerPreservesTautological G) (r : ℝ) (hr : 0 < r) (z : CR) :
    G (nativeEulerFiberScale r z) = nativeEulerFiberScale r (G z) := by
  rw [nativeEulerFiberScale_eq_stretch_log r hr z, nativeEulerFiberScale_eq_stretch_log r hr (G z)]
  exact nativeEulerStretch_commutes_of_alpha G hα z (Real.log r)

#print axioms nativeEulerStretch_pushed_path_velocity
#print axioms nativeEulerStretch_commutes_of_alpha
#print axioms nativeEulerFiberScale_eq_stretch_log
#print axioms nativeEulerFiberScale_commutes_positive
end CannasHarness.Smooth.HW03ActualCotangentEuler
