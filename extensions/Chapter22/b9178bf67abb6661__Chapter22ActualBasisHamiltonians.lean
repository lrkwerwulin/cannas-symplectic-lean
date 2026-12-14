import CannasHarness.Chapter22ActualCompactAbelianMoment

/-! The literal individual Hamiltonians on a Lie-algebra basis suffice.
Construct their unique dual-valued map with the prescribed components. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch22MomentBasis

variable {D E M κ : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [Fintype κ]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IDual" => 𝓘(ℝ,D →L[ℝ] ℝ)
variable (b : Module.Basis κ ℝ D) (H : κ → M → ℝ)

def basisMoment (p : M) : D →L[ℝ] ℝ :=
  ∑ i, H i p • (b.coord i).toContinuousLinearMap

omit [TopologicalSpace M] in
theorem basisMoment_apply_basis (p : M) (i : κ) : basisMoment b H p (b i) = H i p := by
  classical
  unfold basisMoment
  simp only [sum_apply,smul_apply,smul_eq_mul]
  change (∑ j, H j p * b.coord j (b i)) = _
  simp [Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem basisMoment_smooth (h : ∀ i, ContMDiff IM IR ∞ (H i)) :
    ContMDiff IM IDual ∞ (basisMoment b H) := by
  classical
  have ok (s : Finset κ) : ContMDiff IM IDual ∞
      (fun p => ∑ i ∈ s, H i p • (b.coord i).toContinuousLinearMap) := by
    induction s using Finset.induction_on with
    | empty =>
      have hh : ContMDiff IM IDual ∞ (fun _ : M => (0 : D →L[ℝ] ℝ)) := contMDiff_const
      simpa only [Finset.sum_empty] using hh
    | @insert i s hi ih =>
      let f : M → D →L[ℝ] ℝ := fun p => H i p • (b.coord i).toContinuousLinearMap
      have hf : ContMDiff IM IDual ∞ f := (h i).smul contMDiff_const
      have hadd : ContMDiff IM IDual ∞ (fun p => f p + ∑ j ∈ s,
          H j p • (b.coord j).toContinuousLinearMap) := hf.add ih
      simpa only [Finset.sum_insert hi, f] using hadd
  exact ok Finset.univ

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [IsManifold 𝓘(ℝ,D) ∞ G] [ConnectedSpace G] [CompactSpace G]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)

theorem basisMoment_isMomentMap (hψ : ψ.IsSymplectic w)
    (hH : ∀ i, ContMDiff IM IR ∞ (H i))
    (hb : ∀ i p (v : E), mfderiv IM IR (H i) p v =
      w.form.eval₂ p (ψ.fundamental (b i) p) v) :
    IsMomentMap ψ w (basisMoment b H) := by
  apply (moment_map_iff_basis_only ψ w hψ b _).2
  refine ⟨basisMoment_smooth b H hH,?_⟩
  intro i p v
  rw [show (fun q => basisMoment b H q (b i)) = H i by
    exact funext fun q => basisMoment_apply_basis b H q i]
  exact hb i p v

theorem exists_unique_with_basis_hamiltonians (hψ : ψ.IsSymplectic w)
    (hH : ∀ i, ContMDiff IM IR ∞ (H i))
    (hb : ∀ i p (v : E), mfderiv IM IR (H i) p v =
      w.form.eval₂ p (ψ.fundamental (b i) p) v) :
    ∃! μ : M → D →L[ℝ] ℝ, IsMomentMap ψ w μ ∧
      ∀ i p, μ p (b i) = H i p := by
  refine ⟨basisMoment b H,
    ⟨basisMoment_isMomentMap b H ψ w hψ hH hb,fun i p => basisMoment_apply_basis b H p i⟩,?_⟩
  rintro μ ⟨_,h⟩
  funext p
  have he : (μ p).toLinearMap = (basisMoment b H p).toLinearMap :=
    b.ext fun i => (h i p).trans (basisMoment_apply_basis b H p i).symm
  exact ContinuousLinearMap.ext (fun x => DFunLike.congr_fun he x)

#print axioms basisMoment_apply_basis
#print axioms basisMoment_smooth
#print axioms basisMoment_isMomentMap
#print axioms exists_unique_with_basis_hamiltonians
end CannasHarness.Smooth.Ch22MomentBasis
