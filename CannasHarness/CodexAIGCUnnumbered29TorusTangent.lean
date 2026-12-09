import CannasHarness.CodexAIGCUnnumbered29TorusSmooth
import CannasHarness.CodexAIGCUnnumbered28Torus
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The period-one tangent identification of the actual product circle. -/
set_option autoImplicit false
noncomputable section
open Set Topology
open scoped ContDiff Manifold
namespace CannasHarness.Delzant

theorem ch29TorusLift_contMDiff (n : ℕ) :
    letI := ch29TorusChartedSpace n
    ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ch29TorusModel n) ∞
      (ch28TorusLift : (Fin n → ℝ) → Fin n → Circle) := by
  letI := ch29TorusChartedSpace n
  letI := ch29TorusIsManifold n
  intro p
  let y := (ch28TorusLift p : Fin n → Circle)
  apply (contMDiffAt_iff_target_of_mem_source (y := y) (mem_chart_source _ y)).2
  refine ⟨ch28TorusLift_continuous.continuousAt, ?_⟩
  apply contMDiffAt_pi_space.mpr
  intro i
  let g (x : Fin n → ℝ) := Circle.exp (2 * Real.pi * x i)
  have hg : ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 1)) ∞ g := by
    exact contMDiff_circleExp.comp
      ((contDiff_const.mul ((ContinuousLinearMap.proj (R := ℝ) i :
        (Fin n → ℝ) →L[ℝ] ℝ).contDiff)).contMDiff)
  let e := chartAt (EuclideanSpace ℝ (Fin 1)) (y i)
  have he : ContMDiffAt 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
      𝓘(ℝ,EuclideanSpace ℝ (Fin 1)) ∞ e (g p) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (y i)) (mem_chart_source _ _)
  change ContMDiffAt 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 1)) ∞ (e ∘ g) p
  exact he.comp p (hg p)

private theorem ch29TorusComplexInclusion_contMDiff (n : ℕ) :
    letI := ch29TorusChartedSpace n
    ContMDiff 𝓘(ℝ,ch29TorusModel n) 𝓘(ℝ,Fin n → ℂ) ∞
      (fun z : Fin n → Circle ↦ fun i ↦ (z i : ℂ)) := by
  letI := ch29TorusChartedSpace n
  intro p
  apply contMDiffAt_pi_space.mpr
  intro i
  exact (ch29Circle_contMDiff_coe (p i)).comp p
    (ch29FiniteProduct_contMDiff_eval (V := EuclideanSpace ℝ (Fin 1)) (M := Circle) i p)

/-- Pulling the period-one curve into the actual identity tangent. Since
the source and target tangent bundles have their literal model fibers,
this is an actual manifold derivative, without a stereographic scale guess. -/
def ch29PeriodOneTangentMap (n : ℕ) : (Fin n → ℝ) →L[ℝ] ch29TorusModel n :=
  letI := ch29TorusChartedSpace n
  mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ch29TorusModel n)
    (ch28TorusLift : (Fin n → ℝ) → Fin n → Circle) (0 : Fin n → ℝ)

/-- The ambient complex tangent along the period-one torus lift has
imaginary part 2π times the original real vector. -/
theorem ch29TorusLift_complex_hasDerivAt {n : ℕ} (ξ : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ (ch28TorusLift (t • ξ) i : ℂ))
      (((2 * Real.pi * ξ i : ℝ) : ℂ) * Complex.I) 0 := by
  let k : ℂ := (((2 * Real.pi * ξ i : ℝ) : ℂ) * Complex.I)
  have hreal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 := by
    change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) (0 : ℝ)
    exact Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have h := (hreal.mul_const k).cexp
  have he : (fun t : ℝ ↦ (ch28TorusLift (t • ξ) i : ℂ)) =
      fun t : ℝ ↦ Complex.exp ((t : ℂ) * k) := by
    funext t
    change (Circle.exp (2 * Real.pi * (t • ξ) i) : ℂ) = _
    rw [Circle.coe_exp]
    congr 1
    simp [Pi.smul_apply, smul_eq_mul, k]
    ring
  rw [he]
  simpa [k] using h

theorem ch29PeriodOneTangentMap_injective (n : ℕ) :
    Function.Injective (ch29PeriodOneTangentMap n) := by
  letI := ch29TorusChartedSpace n
  let A (z : Fin n → Circle) (i : Fin n) : ℂ := (z i : ℂ)
  let L := ch29PeriodOneTangentMap n
  have hA : MDifferentiableAt 𝓘(ℝ,ch29TorusModel n) 𝓘(ℝ,Fin n → ℂ)
      A (ch28TorusLift (0 : Fin n → ℝ)) :=
    (ch29TorusComplexInclusion_contMDiff n).contMDiffAt.mdifferentiableAt (by simp)
  have hE : MDifferentiableAt 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ch29TorusModel n)
      ch28TorusLift 0 := (ch29TorusLift_contMDiff n).contMDiffAt.mdifferentiableAt (by simp)
  have hd : mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin n → ℂ) (A ∘ ch28TorusLift) 0 =
      (mfderiv 𝓘(ℝ,ch29TorusModel n) 𝓘(ℝ,Fin n → ℂ) A (ch28TorusLift 0)).comp L :=
    mfderiv_comp 0 hA hE
  have hd' : DifferentiableAt ℝ (A ∘ ch28TorusLift) 0 := (hA.comp 0 hE).differentiableAt
  have hh (ξ : Fin n → ℝ) (i : Fin n) :
      (mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin n → ℂ) (A ∘ ch28TorusLift) 0 ξ) i =
        (((2 * Real.pi * ξ i : ℝ) : ℂ) * Complex.I) := by
    let S : ℝ →L[ℝ] (Fin n → ℝ) := (1 : ℝ →L[ℝ] ℝ).smulRight ξ
    let P := (ContinuousLinearMap.proj (R := ℝ) i : (Fin n → ℂ) →L[ℝ] ℂ)
    have h0 : S 0 = 0 := map_zero S
    have hF : HasFDerivAt (A ∘ ch28TorusLift) (fderiv ℝ (A ∘ ch28TorusLift) 0)
        (S 0) := h0.symm ▸ hd'.hasFDerivAt
    have h := (P.hasFDerivAt.comp 0 (hF.comp 0 S.hasFDerivAt)).hasDerivAt
    have he : (fun t : ℝ ↦ (ch28TorusLift (t • ξ) i : ℂ)) =
        P ∘ (A ∘ ch28TorusLift) ∘ S := by
      funext t
      simp [S, P, A]
    have hK := ch29TorusLift_complex_hasDerivAt ξ i
    rw [he] at hK
    have hEq := h.unique hK
    rw [mfderiv_eq_fderiv]
    change (fderiv ℝ (A ∘ ch28TorusLift) 0 ξ) i = _
    simpa [P,S] using hEq
  intro ξ η he
  funext i
  have ha := congrArg (fun X ↦ (mfderiv 𝓘(ℝ,ch29TorusModel n) 𝓘(ℝ,Fin n → ℂ)
    A (ch28TorusLift 0) X) i) he
  change ((mfderiv 𝓘(ℝ,ch29TorusModel n) 𝓘(ℝ,Fin n → ℂ)
    A (ch28TorusLift 0)).comp L) ξ i = ((mfderiv 𝓘(ℝ,ch29TorusModel n) 𝓘(ℝ,Fin n → ℂ)
    A (ch28TorusLift 0)).comp L) η i at ha
  rw [← hd] at ha
  have hω := (hh ξ i).symm.trans (ha.trans (hh η i))
  have hi := congrArg Complex.im hω
  simp [Complex.mul_im] at hi
  exact hi

/-- The period-one lift differentiates to a linear equivalence onto the
actual identity tangent of the torus, for every n including zero. -/
def ch29PeriodOneTangentEquiv (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] ch29TorusModel n := by
  let L := (ch29PeriodOneTangentMap n).toLinearMap
  have hd : Module.finrank ℝ (Fin n → ℝ) = Module.finrank ℝ (ch29TorusModel n) := by
    simp [ch29TorusModel, Module.finrank_pi_fintype, finrank_euclideanSpace]
  exact LinearEquiv.ofBijective L ⟨ch29PeriodOneTangentMap_injective n,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
      (ch29PeriodOneTangentMap_injective n)⟩

end CannasHarness.Delzant
#print axioms CannasHarness.Delzant.ch29TorusLift_contMDiff
#print axioms CannasHarness.Delzant.ch29PeriodOneTangentMap_injective

#print axioms CannasHarness.Delzant.ch29PeriodOneTangentEquiv
