import CannasHarness.CodexAIGCChapter20ChartDynamics
import CannasHarness.CodexAIGCUnnumbered04CotangentGeneratingMap
import CannasHarness.CodexAIGCUnnumbered02CotangentSymplectic

/-! # Canonical contraction and actual cotangent chart coordinates
Cannas da Silva §20.3, proof of Theorem 20.10, PDF 131:b005–132:b001.
The already formalized canonical chart pullback is reused. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Bundle Set Filter Topology

namespace CannasHarness.Smooth.Ch20Bundle

open Ch11ContactAnnihilator

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I" => 𝓘(ℝ,E)
local notation "C" => CotangentBundle E M
local notation "V" => CotangentModel E
local notation "IC" => 𝓘(ℝ,CotangentModel E)
local notation "R" => 𝓘(ℝ,ℝ)

/-- The coordinate pair used by the dynamics proof is exactly the
native bundle chart on its source, rather than an equivalent carrier. -/
theorem phaseCoordinates_eq_chartAt (a q : C) :
    phaseCoordinates a.proj q = chartAt V a q := by
  have heC : chartAt V a =
      (trivializationAt (E →L[ℝ] ℝ) (CotangentFiber E M) a.proj).toOpenPartialHomeomorph ≫ₕ
      (chartAt E a.proj).prod (OpenPartialHomeomorph.refl (E →L[ℝ] ℝ)) :=
    FiberBundle.chartedSpace_chartAt a
  rw [heC]
  rfl

/-- The native induced cotangent chart is defined precisely over the
base chart source. -/
theorem mem_cotangentChart_source_iff (a q : C) :
    q ∈ (chartAt V a).source ↔ q.proj ∈ (chartAt E a.proj).source := by
  have heC : chartAt V a =
      (trivializationAt (E →L[ℝ] ℝ) (CotangentFiber E M) a.proj).toOpenPartialHomeomorph ≫ₕ
      (chartAt E a.proj).prod (OpenPartialHomeomorph.refl (E →L[ℝ] ℝ)) :=
    FiberBundle.chartedSpace_chartAt a
  rw [heC]
  change q ∈ (trivializationAt (E →L[ℝ] ℝ) (CotangentFiber E M) a.proj).source ∧
    (trivializationAt (E →L[ℝ] ℝ) (CotangentFiber E M) a.proj q).1 ∈
      (chartAt E a.proj).source ∧ _ ↔ _
  change q ∈ (trivializationAt (E →L[ℝ] ℝ) (CotangentFiber E M) a.proj).source ∧
    q.proj ∈ (chartAt E a.proj).source ∧ True ↔ _
  rw [hom_trivializationAt_source]
  change q.proj ∈ (trivializationAt E (TangentSpace I) a.proj).baseSet ∩
    (trivializationAt ℝ (Trivial M ℝ) a.proj).baseSet ∧ _ ↔ _
  change (q.proj ∈ (trivializationAt E (TangentSpace I) a.proj).baseSet ∧
    q.proj ∈ (Set.univ : Set M)) ∧ _ ↔ _
  simp [TangentBundle.trivializationAt_baseSet]

/-- The global contraction equation at a velocity is exactly the
fixed-chart canonical contraction equation at its pushforward.
The Hamiltonian in this statement is pulled back by the real inverse chart. -/
theorem canonical_contraction_iff_phaseCoordinates
    (H : C → ℝ) (a q : C)
    (hq : q.proj ∈ (chartAt E a.proj).source)
    (hH : MDifferentiableAt IC R H q)
    (v : TangentSpace IC q) :
    (∀ u : TangentSpace IC q,
      Form.eval₂ canonicalCotangentForm q v u = mfderiv IC R H q u) ↔
    (∀ u : V, generatingCoordinateOmega E
      ![mfderiv IC IC (phaseCoordinates a.proj) q v, u] =
      fderiv ℝ (H ∘ (chartAt V a).symm) (phaseCoordinates a.proj q) u) := by
  letI : IsManifold IC ∞ C := Ch02Cotangent.cotangent_manifold
  have heq : phaseCoordinates a.proj = chartAt V a :=
    funext (phaseCoordinates_eq_chartAt a)
  rw [heq]
  let c := chartAt V a
  have hs : q ∈ c.source := (mem_cotangentChart_source_iff a q).2 hq
  have ht : c q ∈ c.target := c.map_source hs
  let A := mfderiv IC IC c q
  let B := mfderiv IC IC c.symm (c q)
  have hc : c.symm (c q) = q := c.left_inv hs
  have hx := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (x := a)
    (show q ∈ (extChartAt IC a).source from by rwa [extChartAt_source])
  have hy := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (x := a)
    (show q ∈ (extChartAt IC a).source from by rwa [extChartAt_source])
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
    mfderivWithin_univ] at hx hy
  have hBA (u : TangentSpace IC q) : B (A u) = u :=
    congrArg (fun L : V →L[ℝ] V ↦ L (show V from u)) hx
  have hAB (u : V) : A (B u) = u :=
    congrArg (fun L : V →L[ℝ] V ↦ L u) hy
  have hform (u : TangentSpace IC q) :
      Form.eval₂ canonicalCotangentForm q v u =
        generatingCoordinateOmega E ![A v, A u] := by
    rw [Form.eval₂, canonicalCotangentForm_eq_chart_pullback a q hs]
    change generatingCoordinateOmega E (A ∘ ![v,u]) = _
    congr 1
    funext j
    fin_cases j <;> rfl
  have hcd : MDifferentiableAt IC IC c.symm (c q) :=
    (contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas («I» := 𝓘(ℝ,CotangentModel E)) (n := ∞) a) ht)
      |>.mdifferentiableAt (by simp)
  have hH' : MDifferentiableAt IC R H (c.symm (c q)) := hc.symm ▸ hH
  have hh := mfderiv_comp (c q) hH' hcd
  rw [mfderiv_eq_fderiv] at hh
  have hder (u : V) :
      fderiv ℝ (H ∘ c.symm) (c q) u = mfderiv IC R H q (B u) := by
    have he := congrArg (fun L : V →L[ℝ] ℝ ↦ L u) hh
    change _ = mfderiv IC R H (c.symm (c q)) (B u) at he
    rwa [hc] at he
  constructor
  · intro h u
    rw [hder, ← h (B u), hform, hAB]
  · intro h u
    rw [hform]
    have hh' := h (A u)
    change generatingCoordinateOmega E ![A v,A u] =
      fderiv ℝ (H ∘ c.symm) (c q) (A u) at hh'
    rw [hder, hBA] at hh'
    exact hh'

/-- The same exact transport along an actual differentiable cotangent
curve, using the time chain rule rather than a supplied coordinate velocity. -/
theorem canonical_curve_iff_chartHamiltonEquation
    (H : C → ℝ) (a : C) (q : ℝ → C) (t : ℝ)
    (hs : (q t).proj ∈ (chartAt E a.proj).source)
    (hq : MDifferentiableAt R IC q t) (hH : MDifferentiableAt IC R H (q t)) :
    (∀ u : TangentSpace IC (q t), Form.eval₂ canonicalCotangentForm (q t)
      (mfderiv R IC q t (show ℝ from 1)) u = mfderiv IC R H (q t) u) ↔
    ChartHamiltonEquation (H ∘ (chartAt V a).symm) (phaseCoordinates a.proj ∘ q) t := by
  letI : IsManifold IC ∞ C := Ch02Cotangent.cotangent_manifold
  have heq : phaseCoordinates a.proj = chartAt V a := funext (phaseCoordinates_eq_chartAt a)
  have hchart : MDifferentiableAt IC IC (phaseCoordinates a.proj) (q t) := by
    rw [heq]
    exact (contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas («I» := 𝓘(ℝ,CotangentModel E)) (n := ∞) a)
      ((mem_cotangentChart_source_iff a (q t)).2 hs)).mdifferentiableAt (by simp)
  have h := mfderiv_comp t hchart hq
  rw [mfderiv_eq_fderiv] at h
  have hd : deriv (phaseCoordinates a.proj ∘ q) t =
      mfderiv IC IC (phaseCoordinates a.proj) (q t) (mfderiv R IC q t (show ℝ from 1)) := by
    exact congrArg (fun L : ℝ →L[ℝ] V ↦ L 1) h
  rw [ChartHamiltonEquation, hd]
  exact canonical_contraction_iff_phaseCoordinates H a (q t) hs hH _

#print axioms canonical_curve_iff_chartHamiltonEquation
#print axioms canonical_contraction_iff_phaseCoordinates
#print axioms phaseCoordinates_eq_chartAt
#print axioms mem_cotangentChart_source_iff
end CannasHarness.Smooth.Ch20Bundle
