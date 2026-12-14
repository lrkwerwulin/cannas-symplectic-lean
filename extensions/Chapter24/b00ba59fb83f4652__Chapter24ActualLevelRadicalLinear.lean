import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Finite-dimensional dual factorization for the first level in
Cannas §24.3: the pullback radical is the exact generator range. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set

namespace CannasHarness.Smooth.Ch24ActualLevelRadicalLinear

variable {C E K : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

omit [NormedAddCommGroup K] [NormedSpace ℝ K] in
/-- A covector that kills a surjective dual-valued map's kernel really
is evaluation on a single vector after that map. -/
theorem annihilator_is_evaluation (B : E →L[ℝ] (C →L[ℝ] ℝ))
    (hB : Surjective B) (θ : E →L[ℝ] ℝ)
    (hθ : ∀ v : E, B v = 0 → θ v = 0) :
    ∃ X : C, ∀ v : E, θ v = B v X := by
  obtain ⟨s,hs⟩ := B.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hB)
  let α : Module.Dual ℝ (Module.Dual ℝ C) :=
    (θ.comp s).toLinearMap.comp LinearMap.toContinuousLinearMap.toLinearMap
  obtain ⟨X,hX⟩ := (Module.evalEquiv ℝ C).surjective α
  refine ⟨X,fun v ↦ ?_⟩
  have hsub : B (v - s (B v)) = 0 := by
    have hh : B (s (B v)) = B v := DFunLike.congr_fun hs (B v)
    rw [map_sub,hh,sub_self]
  have hs₁ : θ v = θ (s (B v)) := by
    apply sub_eq_zero.mp
    rw [←map_sub]
    exact hθ _ hsub
  have he := congrArg (fun l : Module.Dual ℝ (Module.Dual ℝ C) ↦ l (B v).toLinearMap) hX
  change B v X = θ (s (LinearMap.toContinuousLinearMap ((B v).toLinearMap))) at he
  have hv : LinearMap.toContinuousLinearMap ((B v).toLinearMap) = B v := by ext u; rfl
  rw [hv] at he
  exact hs₁.trans he.symm

/-- The same radical, as a set of actual level tangents, is the range
of the very linear map giving the action's infinitesimal generators. -/
theorem native_pullback_radical_eq_generator_range
    (Ω : E [⋀^Fin 2]→L[ℝ] ℝ)
    (hn : ∀ u : E, (∀ v : E, Ω ![u,v] = 0) → u = 0)
    (J : K →L[ℝ] E) (B : E →L[ℝ] (C →L[ℝ] ℝ)) (S : C →L[ℝ] K)
    (hJ : Injective J) (hJK : J.toLinearMap.range = B.toLinearMap.ker)
    (hB : Surjective B)
    (hH : ∀ (X : C) (v : E), B v X = Ω ![J (S X),v]) :
    {u : K | ∀ v : K, Ω ![J u,J v] = 0} = range S := by
  ext u
  constructor
  · intro hu
    let θ : E →L[ℝ] ℝ :=
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm
        (Ω.curryLeft (J u))
    have eval (v : E) : θ v = Ω ![J u,v] := by
      change Ω (Matrix.vecCons (J u) (fun _ : Fin 1 ↦ v)) = Ω ![J u,v]
      congr 1
      funext i
      fin_cases i <;> rfl
    obtain ⟨X,hX⟩ := annihilator_is_evaluation B hB θ (by
      intro v hv
      have hvr : v ∈ J.toLinearMap.range := by
        rw [hJK]
        exact hv
      obtain ⟨t,ht⟩ := hvr
      rw [eval,← show J t = v from ht]
      exact hu t)
    refine ⟨X,hJ ?_⟩
    have hF : ∀ v : E, Ω ![J (S X),v] = Ω ![J u,v] :=
      fun v ↦ (hH X v).symm.trans ((hX v).symm.trans (eval v))
    have hZ : J (S X) - J u = 0 := hn _ (by
      intro v
      have hh := DFunLike.congr_fun ((Ω.curryLeft).map_sub (J (S X)) (J u)) (fun _ : Fin 1 ↦ v)
      have hev (x : E) : Ω.curryLeft x (fun _ : Fin 1 ↦ v) = Ω ![x,v] := by
        rw [ContinuousAlternatingMap.curryLeft_apply_apply]
        congr 1
        funext i
        fin_cases i <;> rfl
      rw [ContinuousAlternatingMap.sub_apply,hev,hev,hev] at hh
      rw [hh,hF,sub_self])
    exact sub_eq_zero.mp hZ
  · rintro ⟨X,rfl⟩ v
    have hJv : J v ∈ B.toLinearMap.ker := hJK ▸ ⟨v,rfl⟩
    have hb : B (J v) = 0 := hJv
    exact (hH X (J v)).symm.trans (DFunLike.congr_fun hb X)

#print axioms annihilator_is_evaluation
#print axioms native_pullback_radical_eq_generator_range
end CannasHarness.Smooth.Ch24ActualLevelRadicalLinear

