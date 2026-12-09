import CannasHarness.NativeIntegralCriticalWitness
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false
noncomputable section
open Set ChartedSpace Function
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27NativeRegularValueDensity

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27ActualScalarCriticalValues Ch27NativeIntegralCriticalWitness

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- The actual critical values of a compact Hamiltonian torus moment map
are contained in a countable union of affine hyperplanes. Consequently the
regular values (including values with empty fiber) are dense. -/
theorem actualMomentMap_dense_regularValues [CompactSpace M] (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    let W := TorusVector n →L[ℝ] ℝ
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → W),
      IsMomentMap ψ w μ → ψ.IsSymplectic w →
      Dense {y : W | ∀ p : M, μ p = y →
        Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,W) μ p : E →L[ℝ] W)} := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro W ψ w μ hm hψ
  letI := FiniteDimensional.complete ℝ W
  let Z := {z : Fin n → ℤ // z ≠ 0}
  let dir (z : Z) : TorusVector n := fun i ↦ (z.val i : ℝ)
  let l (z : Z) : W →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (dir z)
  have hdir (z : Z) : dir z ≠ 0 := by
    intro he
    apply z.property
    funext i
    exact Int.cast_eq_zero.mp (congrFun he i : (z.val i : ℝ) = 0)
  have hl (z : Z) : l z ≠ 0 := by
    intro he
    obtain ⟨i,hi⟩ : ∃ i, dir z i ≠ 0 := by
      by_contra! H
      exact hdir z (funext H)
    exact hi (congrArg (fun L : W →L[ℝ] ℝ ↦ L (ContinuousLinearMap.proj i)) he)
  let C (z : Z) : Set M := {p |
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q (dir z)) p : E →L[ℝ] ℝ) = 0}
  let T (z : Z) : Set ℝ := (fun q ↦ μ q (dir z)) '' C z
  have hT (z : Z) : (T z).Finite :=
    actualMomentComponent_finite_criticalValues n ψ w μ hm hψ (dir z)
  letI (z : Z) : Countable (T z) := (hT z).countable.to_subtype
  let J := Σ z : Z, T z
  let Bad : Set W := {y | ∃ p : M, μ p = y ∧
    ¬Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,W) μ p : E →L[ℝ] W)}
  have hbad : Bad ⊆ ⋃ j : J, (l j.1) ⁻¹' {j.2.val} := by
    rintro y ⟨p,rfl,hnot⟩
    let D : E →L[ℝ] W := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,W) μ p
    have hr : D.toLinearMap.range < ⊤ := by
      rw [lt_top_iff_ne_top]
      exact fun h ↦ hnot (LinearMap.range_eq_top.mp h)
    obtain ⟨a,ha,ha0⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hr inferInstance
    let e : Module.Dual ℝ (TorusVector n) ≃ₗ[ℝ] W := LinearMap.toContinuousLinearMap
    let a' : Module.Dual ℝ (Module.Dual ℝ (TorusVector n)) := a.comp e.toLinearMap
    let X := (Module.evalEquiv ℝ (TorusVector n)).symm a'
    have hx (d : W) : d X = a d := by
      have h := Module.apply_evalEquiv_symm_apply ℝ (TorusVector n) (e.symm d) a'
      have h' : d X = a (e (e.symm d)) := h
      rwa [e.apply_symm_apply] at h'
    have hX : X ≠ 0 := by
      intro he
      apply ha
      ext d
      change a d = 0
      rw [← hx,he,map_zero]
    let L : W →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
    have hD : L.comp D = 0 := by
      ext b
      change D b X = 0
      rw [hx]
      have h := Submodule.mem_map_of_mem (f := a) (LinearMap.mem_range_self D.toLinearMap b)
      rw [ha0, Submodule.mem_bot] at h
      exact h
    have hd := mfderiv_comp p
      ((L.contDiff.contMDiff : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,ℝ) ∞ L).mdifferentiableAt (by simp))
      (hm.smooth.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, L.fderiv] at hd
    have hc : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q X) p : E →L[ℝ] ℝ) = 0 :=
      hd.trans hD
    obtain ⟨z,hz,hcrit⟩ := actualMomentComponent_exists_integral_critical n ψ w μ hm p X hX hc
    let zz : Z := ⟨z,hz⟩
    exact mem_iUnion.mpr ⟨⟨zz, ⟨μ p (dir zz), ⟨p,hcrit,rfl⟩⟩⟩, rfl⟩
  have h := BaireHyperplanes.dense_compl_hyperplane_cover Bad
    (fun j : J ↦ l j.1) (fun j : J ↦ j.2.val) (fun j ↦ hl j.1) hbad
  refine h.mono ?_
  intro y hy p hp
  by_contra hnot
  exact hy ⟨p,hp,hnot⟩

end CannasHarness.Smooth.Ch27NativeRegularValueDensity
