import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Tactic.Ring

/-! The original unnumbered exercise directly after Definition 18.7:
Leibniz for the genuine manifold Hamiltonian bracket. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

noncomputable section
open ContinuousLinearMap ContinuousAlternatingMap
open scoped ContDiff Manifold

namespace CannasHarness.Ch18OriginalPoissonLeibniz

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

abbrev NativeTwoForm (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  (p : M) → TangentSpace 𝓘(ℝ,E) p [⋀^Fin 2]→L[ℝ] ℝ

def twoFormValue (W : NativeTwoForm E M) (p : M) (u v : TangentSpace IE p) : ℝ :=
  (W p) ![u,v]

def NativeNondegenerate (W : NativeTwoForm E M) : Prop :=
  ∀ (p : M) (u : TangentSpace IE p), (∀ v : TangentSpace IE p, twoFormValue W p u v = 0) → u = 0

private abbrev oneFormEquiv :
    (E →L[ℝ] ℝ) ≃ₗ[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).toLinearEquiv

private def leftContraction (W : NativeTwoForm E M) (p : M) :
    E →ₗ[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
  (show E [⋀^Fin 2]→L[ℝ] ℝ from W p).curryLeft.toLinearMap

omit [FiniteDimensional ℝ E] in
private theorem leftContraction_injective (W : NativeTwoForm E M)
    (hW : NativeNondegenerate W) (p : M) : Function.Injective (leftContraction W p) := by
  intro x y hxy
  have hz : leftContraction W p (x-y) = 0 := by rw [map_sub,hxy,sub_self]
  apply sub_eq_zero.mp
  apply hW p (x-y)
  intro v
  have hh := congrArg (fun a : E [⋀^Fin 1]→L[ℝ] ℝ => a ![v]) hz
  exact hh

private def formCotangent (W : NativeTwoForm E M) (hW : NativeNondegenerate W) (p : M) :
    E ≃ₗ[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) := by
  let B : Module.Dual ℝ E ≃ₗ[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
    LinearMap.toContinuousLinearMap.trans oneFormEquiv
  letI : FiniteDimensional ℝ (E [⋀^Fin 1]→L[ℝ] ℝ) :=
    FiniteDimensional.of_injective B.symm.toLinearMap B.symm.injective
  have he : Module.finrank ℝ E = Module.finrank ℝ (E [⋀^Fin 1]→L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm.trans B.finrank_eq
  exact (leftContraction W p).linearEquivOfInjective (leftContraction_injective W hW p) he

private def solveCotangent (W : NativeTwoForm E M) (hW : NativeNondegenerate W) (p : M) :
    (E →L[ℝ] ℝ) ≃ₗ[ℝ] E :=
  oneFormEquiv.trans (formCotangent W hW p).symm

/-- The unique genuine vector where the stated positive contraction is
the true manifold differential. No auxiliary metric is chosen. -/
def nativeHamiltonVector (W : NativeTwoForm E M) (hW : NativeNondegenerate W)
    (H : M → ℝ) (p : M) : TangentSpace IE p :=
  solveCotangent W hW p (mfderiv IE IR H p)

theorem nativeHamiltonVector_contract (W : NativeTwoForm E M) (hW : NativeNondegenerate W)
    (H : M → ℝ) (p : M) (v : TangentSpace IE p) :
    twoFormValue W p (nativeHamiltonVector W hW H p) v = mfderiv IE IR H p v := by
  have he := (formCotangent W hW p).apply_symm_apply
    (oneFormEquiv (show E →L[ℝ] ℝ from mfderiv IE IR H p))
  have hh := congrArg (fun a : E [⋀^Fin 1]→L[ℝ] ℝ => a ![v]) he
  exact hh

theorem nativeHamiltonVector_unique (W : NativeTwoForm E M) (hW : NativeNondegenerate W)
    (H : M → ℝ) (p : M) (x : TangentSpace IE p)
    (hx : ∀ v : TangentSpace IE p, twoFormValue W p x v = mfderiv IE IR H p v) :
    nativeHamiltonVector W hW H p = x := by
  apply leftContraction_injective W hW p
  ext a
  obtain ha : a = ![a 0] := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  rw [ha]
  exact (nativeHamiltonVector_contract W hW H p (a 0)).trans (hx (a 0)).symm

theorem nativeHamiltonVector_mul (W : NativeTwoForm E M) (hW : NativeNondegenerate W)
    {g h : M → ℝ} {p : M} (hg : MDifferentiableAt IE IR g p) (hh : MDifferentiableAt IE IR h p) :
    nativeHamiltonVector W hW (g*h) p =
      g p • nativeHamiltonVector W hW h p + h p • nativeHamiltonVector W hW g p := by
  have hd := (hg.hasMFDerivAt.mul hh.hasMFDerivAt).mfderiv
  let G : E →L[ℝ] ℝ := mfderiv IE IR g p
  let K : E →L[ℝ] ℝ := mfderiv IE IR h p
  let D : E →L[ℝ] ℝ := mfderiv IE IR (g*h) p
  have hd' : D = g p • K + h p • G := hd
  change solveCotangent W hW p D =
    g p • solveCotangent W hW p K + h p • solveCotangent W hW p G
  rw [hd',map_add,map_smul,map_smul]

/-- The original order of the two Hamiltonian fields is retained. -/
def nativePoisson (W : NativeTwoForm E M) (hW : NativeNondegenerate W)
    (f g : M → ℝ) (p : M) : ℝ :=
  twoFormValue W p (nativeHamiltonVector W hW f p) (nativeHamiltonVector W hW g p)

/-- The original exercise, using native manifold derivatives of the real
functions and the actual pointwise nondegenerate tensor. No closedness
hypothesis is needed for this particular (non-Jacobi) law. -/
theorem original_poisson_leibniz_at (W : NativeTwoForm E M) (hW : NativeNondegenerate W)
    (f : M → ℝ) {g h : M → ℝ} {p : M} (hg : MDifferentiableAt IE IR g p)
    (hh : MDifferentiableAt IE IR h p) :
    nativePoisson W hW f (g*h) p =
      nativePoisson W hW f g p * h p + g p * nativePoisson W hW f h p := by
  let a : E [⋀^Fin 2]→L[ℝ] ℝ := W p
  let u : E := nativeHamiltonVector W hW f p
  let x : E := nativeHamiltonVector W hW g p
  let y : E := nativeHamiltonVector W hW h p
  let L : E →L[ℝ] ℝ := oneFormEquiv.symm (a.curryLeft u)
  have hL (z : E) : L z = twoFormValue W p u z := by
    change (oneFormEquiv (oneFormEquiv.symm (a.curryLeft u))) ![z] = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  unfold nativePoisson
  rw [nativeHamiltonVector_mul W hW hg hh]
  change twoFormValue W p u (g p • y + h p • x) =
    twoFormValue W p u x * h p + g p * twoFormValue W p u y
  rw [← hL, ← hL, ← hL, map_add, map_smul,map_smul]
  simp only [smul_eq_mul]
  ring

theorem original_poisson_leibniz (W : NativeTwoForm E M) (hW : NativeNondegenerate W)
    (f : M → ℝ) {g h : M → ℝ} (hg : MDifferentiable IE IR g) (hh : MDifferentiable IE IR h) :
    nativePoisson W hW f (g*h) =
      nativePoisson W hW f g * h + g * nativePoisson W hW f h := by
  funext p
  exact original_poisson_leibniz_at W hW f (hg p) (hh p)

#print axioms nativeHamiltonVector_contract
#print axioms nativeHamiltonVector_unique
#print axioms nativeHamiltonVector_mul
#print axioms original_poisson_leibniz_at
#print axioms original_poisson_leibniz

end CannasHarness.Ch18OriginalPoissonLeibniz
