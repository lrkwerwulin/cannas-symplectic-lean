import CannasHarness.NativeIntegralCriticalWitness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false
noncomputable section
open Set ChartedSpace Function
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27NativeRegularPointDensity

open Ch27IntegerTorus Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentCriticalLocus Ch27TorsionRigidity Ch27NativeIntegralCriticalWitness

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

private def integralDirection {n : ℕ} (z : Fin n → ℤ) : TorusVector n :=
  fun i ↦ (z i : ℝ)

private def oneParameterHom {n : ℕ} (X : TorusVector n) : Multiplicative ℝ →* PeriodOneGroup n where
  toFun t := periodOneTorusOneParameter X t.toAdd
  map_one' := periodOneTorusOneParameter_zero X
  map_mul' s t := periodOneTorusOneParameter_add X s.toAdd t.toAdd

/-- Rational times in an actual integer one-parameter subgroup are torsion. -/
theorem integralDirection_rat_time_pow_eq_one {n : ℕ} (z : Fin n → ℤ) (t : ℚ) :
    (periodOneTorusOneParameter (integralDirection z) (t : ℝ)) ^ t.den = 1 := by
  let f := oneParameterHom (integralDirection z)
  change f (Multiplicative.ofAdd (t : ℝ)) ^ t.den = 1
  rw [← map_pow]
  have ht : (t.den : ℝ) * (t : ℝ) = (t.num : ℝ) := by
    rw [mul_comm, Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr t.den_nz)]
  change quotientCoordinates ((t.den • (t : ℝ)) • integralDirection z) = 0
  rw [nsmul_eq_mul, ht]
  refine (quotientCoordinates_eq_zero_iff _).2 ⟨fun i ↦ t.num * z i, ?_⟩
  funext i
  exact (Int.cast_mul _ _).symm

omit [FiniteDimensional ℝ E] in
/-- A nontrivial infinitesimal integer direction moves some point at a
rational time, even when the full action has a finite kernel. -/
theorem exists_moving_integral_rat_time (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M) (z : Fin n → ℤ) (p : M),
      ψ.fundamental (integralDirection z) p ≠ 0 →
      ∃ t : ℚ, ψ.action (periodOneTorusOneParameter (integralDirection z) (t : ℝ)) p ≠ p := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ z p hf
  by_contra! h
  let X := integralDirection z
  let g := periodOneTorusOneParameter X
  let o : ℝ → M := fun t ↦ ψ.action (g t) p
  have hpair : Continuous (fun t : ℝ ↦ (g t,p)) :=
    (periodOneTorusOneParameter_continuous X).prodMk continuous_const
  have ho : Continuous o := ψ.smooth.continuous.comp hpair
  let S : Set ℝ := {s | o s = p}
  have hs : IsClosed S := isClosed_eq ho continuous_const
  have hSub : range (Rat.cast : ℚ → ℝ) ⊆ S := by
    rintro _ ⟨t,rfl⟩
    exact h t
  have hU := closure_minimal hSub hs
  rw [Rat.denseRange_cast.closure_eq] at hU
  have hG : range g ⊆ (ψ.stabilizer p : Set (PeriodOneGroup n)) := by
    rintro _ ⟨t,rfl⟩
    exact hU (mem_univ t)
  exact hf ((torus_fundamental_zero_iff_fixed_oneParameter_closure n ψ X p).2
    (fun a ha ↦ closure_minimal hG (Ch27TorusDenseFree.periodOneTorus_stabilizer_isClosed n ψ p) ha))

/-- Actual regular points are dense under infinitesimal effectivity, not
faithfulness of the global torus action. In particular a finite kernel is fine. -/
theorem actualMomentMap_dense_regularPoints [PreconnectedSpace M] [BaireSpace M] (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    let W := TorusVector n →L[ℝ] ℝ
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M) (w : SymplecticForm E M)
      (μ : M → W), IsMomentMap ψ w μ →
      (∀ X : TorusVector n, X ≠ 0 → ∃ p : M, ψ.fundamental X p ≠ 0) →
      Dense {p : M | Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,W) μ p : E →L[ℝ] W)} := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro W ψ w μ hm heff
  let Z := {z : Fin n → ℤ // z ≠ 0}
  have hz (z : Z) : integralDirection z.val ≠ 0 := by
    intro he
    apply z.property
    funext i
    exact Int.cast_eq_zero.mp (congrFun he i : (z.val i : ℝ) = 0)
  have ht (z : Z) : ∃ t : ℚ, ∃ p : M,
      ψ.action (periodOneTorusOneParameter (integralDirection z.val) (t : ℝ)) p ≠ p := by
    obtain ⟨p,hp⟩ := heff _ (hz z)
    obtain ⟨t,ht⟩ := exists_moving_integral_rat_time n ψ z.val p hp
    exact ⟨t,p,ht⟩
  choose t q hq using ht
  let g (z : Z) := periodOneTorusOneParameter (integralDirection z.val) (t z : ℝ)
  let F (z : Z) := {p : M | ψ.action (g z) p = p}
  have hF (z : Z) : IsClosed (F z) ∧ IsNowhereDense (F z) := by
    have hact : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (ψ.action (g z)) :=
      ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
    have hit (i : ℕ) (p : M) : (ψ.action (g z))^[i] p = ψ.action ((g z)^i) p := by
      induction i with
      | zero => simp only [Function.iterate_zero_apply, pow_zero, ψ.one]
      | succ i ih => rw [Function.iterate_succ_apply', ih, pow_succ' (g z) i, ψ.mul]
    have hden : (t z).den - 1 + 1 = (t z).den := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (t z).den_nz)
    have hp : (ψ.action (g z))^[(t z).den - 1 + 1] = id := by
      funext p
      rw [hit, hden, integralDirection_rat_time_pow_eq_one z.val (t z), ψ.one]
      rfl
    exact periodic_fixed_isClosed_isNowhereDense hact ((t z).den - 1) hp ⟨q z,hq z⟩
  let Bad : Set M := {p | ¬Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,W) μ p : E →L[ℝ] W)}
  have hbad : Bad ⊆ ⋃ z, F z := by
    intro p hp
    let D : E →L[ℝ] W := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,W) μ p
    have hr : D.toLinearMap.range < ⊤ := by
      rw [lt_top_iff_ne_top]
      exact fun h ↦ hp (LinearMap.range_eq_top.mp h)
    obtain ⟨a,ha,ha0⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hr inferInstance
    let e : Module.Dual ℝ (TorusVector n) ≃ₗ[ℝ] W := LinearMap.toContinuousLinearMap
    let a' : Module.Dual ℝ (Module.Dual ℝ (TorusVector n)) := a.comp e.toLinearMap
    let X := (Module.evalEquiv ℝ (TorusVector n)).symm a'
    have hx (b : W) : b X = a b := by
      have he := Module.apply_evalEquiv_symm_apply ℝ (TorusVector n) (e.symm b) a'
      have he' : b X = a (e (e.symm b)) := he
      rwa [e.apply_symm_apply] at he'
    have hX : X ≠ 0 := by
      intro he
      apply ha
      ext b
      change a b = 0
      rw [← hx, he, map_zero]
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
    refine mem_iUnion.mpr ⟨zz,?_⟩
    exact (torus_momentComponent_critical_iff_fixed_oneParameter_closure n ψ w μ hm
      (integralDirection z) p).1 hcrit _ (subset_closure (mem_range_self (t zz : ℝ)))
  have h := BaireHyperplanes.dense_complement_of_countable_cover Bad F hbad
    (fun z ↦ (hF z).1) (fun z ↦ by simpa only [IsNowhereDense, (hF z).1.closure_eq] using (hF z).2)
  exact h.mono fun _ hp ↦ Classical.not_not.mp hp

end CannasHarness.Smooth.Ch27NativeRegularPointDensity
