import CannasHarness.Chapter28CorrectedNativeOneCut
import CannasHarness.Chapter28ActualAdjacentComparisonPhases

/-! FINITE native gluing along the constructed ordered original-to-model
cover. Every extension rederives the ACTUAL phase for the accumulated
comparison, then corrects and glues the next native chart. No global
comparison, compatible family, bundle section or global log is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28FiniteOriginalModelGluing
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalProjectiveFibers
open CannasHarness.Chapter29IntervalPrincipalSlices
open CannasHarness.Chapter29IntervalGlobalSymplectic
open CannasHarness.Chapter29IntervalResidualAction
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualSymplectic
open CannasHarness.Chapter29IntervalResidualFullMomentMap
open CannasHarness.Chapter29IntervalMomentFibers
open CannasHarness.Chapter28ActualIntervalModelTopology
open CannasHarness.Chapter28ActualOrderedModelComparisonCover
open CannasHarness.Chapter28ActualAdjacentComparisonPhases
open CannasHarness.Chapter28OneCutHeightHomeomorph
open CannasHarness.Chapter28HamiltonianBandComparison
open CannasHarness.Chapter28CorrectedNativeOneCut
local notation "MI" => 𝓘(ℝ,ℂ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold MI ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
variable {a b : ℝ} [hFact : Fact (a < b)]
local notation "hab" => hFact.out
local instance : ChartedSpace ℂ (OrbitQuotient a b) := actualOrbitChartedSpace hab
local instance : IsManifold MI ∞ (OrbitQuotient a b) := actualOrbit_isManifold hab
local instance : CompactSpace (OrbitQuotient a b) := actualIntervalModel_compact hab
local instance : T2Space (OrbitQuotient a b) := actualIntervalModel_t2 hab
local instance : ConnectedSpace (OrbitQuotient a b) := actualIntervalModel_connected hab
local notation "modelAction" => (residualSmoothAction (a := a) (b := b))
local notation "modelForm" => (actualQuotientSymplecticForm hab)
local notation "modelMoment" => (residualDualMoment a b)

theorem actual_model_effective : (modelAction).IsEffective := by
  intro u hu
  apply residualAction_faithful hab
  funext y
  exact (hu y).trans (residualAction_one y).symm

/-- Repackage an already CONSTRUCTED actual comparison and its already
proved full bands, without modifying its functions or old proof source. -/
def coverComparison (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ)
    (C : ActualOrderedModelComparisonCover (a := a) (b := b) ψ η μ) (i : Fin C.N) :
    HamiltonianBandComparison ψ modelAction η modelForm μ modelMoment := by
  let e := (C.comparisons i).map
  have hgen (y : OrbitQuotient a b) : modelMoment y generatorModel = residualMoment a b y :=
    residualDualMoment_generator a b y
  have hTarget : e.target = (fun y ↦ modelMoment y generatorModel) ⁻¹' C.domain i := by
    rw [C.target_band i]
    ext y
    change residualMoment a b y ∈ C.domain i ↔ modelMoment y generatorModel ∈ C.domain i
    rw [hgen]
  refine ⟨⟨C.domain i,C.domain_open i,e,C.source_band i,hTarget,?_⟩,
    (C.comparisons i).smooth,(C.comparisons i).inverse_smooth,
    (C.comparisons i).equivariant,(C.comparisons i).moment,(C.comparisons i).form⟩
  intro x hx
  exact congrArg (fun ξ : CircleModel →L[ℝ] ℝ ↦ ξ generatorModel) ((C.comparisons i).moment x hx)

/-- Native FINITE extension induction, with a NEW actual phase for the
ACCUMULATED left comparison at every step, not just initial pair phases.
The accumulated actual comparison covers every completed closed cell. -/
theorem exists_prefix_comparison
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective)
    (hRange : Set.range (fun x ↦ μ x generatorModel) = Icc a b)
    (C : ActualOrderedModelComparisonCover (a := a) (b := b) ψ η μ) :
    ∀ k : ℕ, k < C.N → ∃ B : HamiltonianBandComparison ψ modelAction η modelForm μ modelMoment,
      Icc a (C.mesh (k+1)) ⊆ B.domain := by
  intro k
  induction k with
  | zero =>
    intro _hk
    let i : Fin C.N := ⟨0,C.positive⟩
    refine ⟨coverComparison ψ η μ C i,?_⟩
    intro t ht
    apply C.closed_cell i
    change t ∈ Icc (C.mesh 0) (C.mesh 1)
    exact ⟨C.first.trans_le ht.1,ht.2⟩
  | succ k ih =>
    intro hk
    obtain ⟨A,hPrefix⟩ := ih (by omega)
    let i : Fin C.N := ⟨k+1,by omega⟩
    let D := coverComparison ψ η μ C i
    let c := C.mesh (k+1)
    have hcI : c ∈ Ioo a b := by
      have hl := C.strictMono_mesh (show (0 : ℕ) < k+1 by omega)
      have hr := C.strictMono_mesh (show k+1 < C.N by omega)
      exact ⟨C.first.symm.trans_lt hl,hr.trans_eq C.last⟩
    obtain ⟨p,hp⟩ : c ∈ Set.range (fun x ↦ μ x generatorModel) := hRange.symm ▸ ⟨hcI.1.le,hcI.2.le⟩
    change μ p generatorModel = c at hp
    have hpA : p ∈ A.map.source := by
      rw [A.source_band]
      change μ p generatorModel ∈ A.domain
      rw [hp]
      exact hPrefix ⟨hcI.1.le,le_rfl⟩
    have hpD : p ∈ D.map.source := by
      rw [D.source_band]
      change μ p generatorModel ∈ C.domain i
      rw [hp]
      apply C.closed_cell i
      change C.mesh (k+1) ∈ Icc (C.mesh (k+1)) (C.mesh (k+1+1))
      exact ⟨le_rfl,C.strictMono_mesh.monotone (Nat.le_succ (k+1))⟩
    have hpNon := original_interior_point_nonfixed ψ η μ hm hη hEff a b hab hRange p (hp.symm ▸ hcI)
    obtain ⟨E,hDomain,_hLeftUnchanged⟩ :=
      exists_corrected_native_oneCut ψ modelAction η modelForm μ modelMoment hm residualDualMoment_isMomentMap
        hη residualAction_isSymplectic hEff actual_model_effective A D p hpA hpD hpNon
    refine ⟨E,?_⟩
    intro t ht
    rw [hDomain,hp]
    apply (mem_cutDomain _ _ _ _).mpr
    by_cases hle : t ≤ c
    · exact Or.inl ⟨hle,hPrefix ⟨ht.1,hle⟩⟩
    · refine Or.inr ⟨hle,?_⟩
      apply C.closed_cell i
      change t ∈ Icc (C.mesh (k+1)) (C.mesh (k+1+1))
      exact ⟨(lt_of_not_ge hle).le,ht.2⟩

/-- The finite induction produces a genuine actual native comparison
whose source AND target are ENTIRE original/model surfaces. -/
theorem exists_whole_source_target_comparison
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective)
    (hRange : Set.range (fun x ↦ μ x generatorModel) = Icc a b)
    (C : ActualOrderedModelComparisonCover (a := a) (b := b) ψ η μ) :
    ∃ B : HamiltonianBandComparison ψ modelAction η modelForm μ modelMoment,
      B.map.source = univ ∧ B.map.target = univ := by
  obtain ⟨B,hPrefix⟩ := exists_prefix_comparison ψ η μ hm hη hEff hRange C (C.N-1) (by have hp := C.positive;omega)
  have hDom : Icc a b ⊆ B.domain := by
    intro t ht
    apply hPrefix
    simpa only [Nat.sub_add_cancel C.positive,C.last] using ht
  refine ⟨B,eq_univ_of_forall ?_,eq_univ_of_forall ?_⟩
  · intro x
    rw [B.source_band]
    exact hDom (hRange ▸ (Set.mem_range_self x))
  · intro y
    rw [B.target_band]
    apply hDom
    change modelMoment y generatorModel ∈ Icc a b
    have hgen : modelMoment y generatorModel = residualMoment a b y := residualDualMoment_generator a b y
    rw [hgen,← residualMoment_range hab]
    exact Set.mem_range_self y

/-- A TRUE global native Hamiltonian equivariant symplectic equivalence
is obtained from the actual finite native gluing, not supplied as input.
The actual inverse is the inverse of the constructed whole partial map. -/
theorem exists_global_equivalence_from_ordered_cover
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective)
    (hRange : Set.range (fun x ↦ μ x generatorModel) = Icc a b)
    (C : ActualOrderedModelComparisonCover (a := a) (b := b) ψ η μ) :
    ∃ F : M ≃ₘ⟮MI,MI⟯ OrbitQuotient a b,
      (∀ (u : Circle) (x : M), F (ψ.action u x) = residualAction u (F x)) ∧
      (∀ x : M, residualDualMoment a b (F x) = μ x) ∧
      Form.pullback F (actualQuotientSymplecticForm hab).form = η.form := by
  obtain ⟨B,hs,ht⟩ := exists_whole_source_target_comparison ψ η μ hm hη hEff hRange C
  have hxS (x : M) : x ∈ B.map.source := by rw [hs];trivial
  have hyT (y : OrbitQuotient a b) : y ∈ B.map.target := by rw [ht];trivial
  let F : M ≃ₘ⟮MI,MI⟯ OrbitQuotient a b := {
    toFun := B.map
    invFun := B.map.symm
    left_inv := fun x ↦ B.map.left_inv (hxS x)
    right_inv := fun y ↦ B.map.right_inv (hyT y)
    contMDiff_toFun := by
      have hF : ContMDiff MI MI ∞ (B.map : M → OrbitQuotient a b) :=
        contMDiffOn_univ.mp (by simpa only [hs] using B.smooth)
      convert! hF using 1
    contMDiff_invFun := by
      have hI : ContMDiff MI MI ∞ (B.map.symm : OrbitQuotient a b → M) :=
        contMDiffOn_univ.mp (by simpa only [ht] using B.inverse_smooth)
      convert! hI using 1 }
  refine ⟨F,fun u x ↦ B.equivariant u x (hxS x),fun x ↦ B.full_moment x (hxS x),?_⟩
  funext x
  exact B.form x (hxS x)

end CannasHarness.Chapter28FiniteOriginalModelGluing
