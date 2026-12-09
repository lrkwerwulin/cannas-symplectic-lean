import CannasHarness.CodexAIGCChapter11ContactAnnihilatorTopology
import CannasHarness.CodexAIGCUnnumbered02CotangentNaturality
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The canonical form on the actual positive contact annihilator
Cannas da Silva §11.2, physical PDF 73:b001. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Bundle Set Filter Topology

namespace CannasHarness.Smooth.Ch11ContactAnnihilator

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IMdl" => 𝓘(ℝ,E)
local notation "P" => 𝓘(ℝ,E × ℝ)
local notation "CT" => CotangentBundle E M
local notation "J" => 𝓘(ℝ,CotangentModel E)

local instance productCharts : ChartedSpace (E × ℝ) (M × ℝ) := by
  change ChartedSpace (ModelProd E ℝ) (M × ℝ)
  infer_instance

private theorem productManifold : IsManifold P ∞ (M × ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (n := ∞) (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ)) M ℝ

/-- The exponential parametrization, with values in the actual cotangent bundle. -/
def positiveExponential (α : Form E M 1) (p : M × ℝ) : CT :=
  rayPoint α p.1 (Real.exp p.2)

/-- The one-form inside the differential in Proposition 11.2. -/
def exponentialContactForm (α : Form E M 1) : Form (E × ℝ) (M × ℝ) 1 :=
  fun p ↦ Real.exp p.2 • (Form.pullback (E := E × ℝ) (fun q : M × ℝ ↦ q.1) α) p

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem fst_smooth : ContMDiff P IMdl ∞ (@Prod.fst M ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_fst

theorem positiveExponential_contMDiff (α : Form E M 1) (hα : α.IsSmooth) :
    ContMDiff P J ∞ (positiveExponential α) := by
  intro x
  rw [modelWithCornersSelf_prod (E := E) (F := E →L[ℝ] ℝ)]
  refine (contMDiffAt_hom_bundle (IB := IMdl) (IM := P) (positiveExponential α)
    (x₀ := x)).mpr ⟨fst_smooth x, ?_⟩
  change ContMDiffAt P 𝓘(ℝ,E →L[ℝ] ℝ) ∞
    (fun y ↦ coordinateCovector x.1 (positiveExponential α y)) x
  have hs := cotangentSection_contMDiff α hα x.1
  rw [modelWithCornersSelf_prod] at hs
  have hξ := ((contMDiffAt_hom_bundle (IB := IMdl) (IM := IMdl) (cotangentSection α)
    (x₀ := x.1)).mp hs).2
  change ContMDiffAt IMdl 𝓘(ℝ,E →L[ℝ] ℝ) ∞
    (fun p ↦ coordinateCovector x.1 (cotangentSection α p)) x.1 at hξ
  have ht : ContMDiff P 𝓘(ℝ,ℝ) ∞ (@Prod.snd M ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  have hexp : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ Real.exp := Real.contDiff_exp.contMDiff
  have he := (hexp x.2).comp x (ht x)
  exact (he.smul (hξ.comp x (fst_smooth x))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦
      (coordinateCovector_smul x.1 y.1 (Real.exp y.2) (covector α y.1)))

theorem positiveExponential_pullback_tautological (α : Form E M 1) (hα : α.IsSmooth) :
    Form.pullback (positiveExponential α) (tautologicalForm (E := E) (M := M)) =
      exponentialContactForm α := by
  letI := productManifold (E := E) (M := M)
  letI := Ch02Cotangent.cotangent_manifold (E := E) (M := M)
  let projM : CT → M := fun z ↦ z.proj
  have hπ : ContMDiff J IMdl ∞ projM := by
    rw [modelWithCornersSelf_prod]
    exact Bundle.contMDiff_proj (CotangentFiber E M)
  funext p
  have hd : (mfderiv J IMdl projM (positiveExponential α p)).comp
      (mfderiv P J (positiveExponential α) p) = mfderiv P IMdl (@Prod.fst M ℝ) p :=
    (mfderiv_comp p (hπ.mdifferentiableAt (by simp))
      ((positiveExponential_contMDiff α hα).mdifferentiableAt (by simp))).symm
  apply ContinuousAlternatingMap.ext
  intro u
  change Real.exp p.2 * covector α p.1
      (((mfderiv J IMdl projM (positiveExponential α p)).comp
        (mfderiv P J (positiveExponential α) p)) (u 0)) =
    Real.exp p.2 * α p.1 (fun i ↦ mfderiv P IMdl (@Prod.fst M ℝ) p (u i))
  rw [hd]
  congr 1
  rw [covector_apply]
  unfold Form.eval₁
  congr 1
  funext i
  fin_cases i
  rfl

/-- The book's cotangent convention is `-dθ`, but Proposition 11.2 uses
`+d(eᵗπ*α)`; the exponential parametrization therefore gives a minus sign. -/
theorem positiveExponential_pullback_canonical (α : Form E M 1) (hα : α.IsSmooth) :
    Form.pullback (positiveExponential α) (canonicalCotangentForm (E := E) (M := M)) =
      -Form.exteriorDerivative (exponentialContactForm α) := by
  letI := productManifold (E := E) (M := M)
  letI := Ch02Cotangent.cotangent_manifold (E := E) (M := M)
  funext p
  have he := Ch02Cotangent.exteriorDerivative_pullback_real
    (positiveExponential α) (positiveExponential_contMDiff α hα)
    (tautologicalForm (E := E) (M := M)) Ch02Cotangent.tautologicalForm_isSmooth p
  rw [positiveExponential_pullback_tautological α hα] at he
  ext u
  exact congrArg (fun A : (E × ℝ) [⋀^Fin 2]→L[ℝ] ℝ ↦ -(A u)) he.symm

#print axioms positiveExponential_contMDiff
#print axioms positiveExponential_pullback_tautological
#print axioms positiveExponential_pullback_canonical
end CannasHarness.Smooth.Ch11ContactAnnihilator
