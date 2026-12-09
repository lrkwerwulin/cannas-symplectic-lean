import CannasHarness.CodexAIGCChapter24NativeOverlapSmoothEquivalence
import CannasHarness.CodexAIGCChapter24NativeOverlapIsotropy

/-! The actual point stabilizer at the overlap acts on both
diffeomorphic open neighborhoods. Both the native lift and its actual
smooth inverse intertwine the true conjugate inclusions. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open CannasHarness.Smooth.Ch23MomentImage

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ContinuousMul G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {ψ : SmoothAction D G E M} {μ : M → D →L[ℝ] ℝ} {p₁ p₂ : M}
  {P₁ : E →L[ℝ] (orbitLinear ψ p₁).range} {P₂ : E →L[ℝ] (orbitLinear ψ p₂).range}
  {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [NormedSpace ℝ K₁]
  [NormedAddCommGroup K₂] [NormedSpace ℝ K₂]
  {S₁ : NativeSmoothOverlapDisk ψ μ p₁ P₁ K₁} {S₂ : NativeSmoothOverlapDisk ψ μ p₂ P₂ K₂}
  {g : G} {u₀ : K₁} {v₀ : K₂}

/-- Genuine smooth coordinate equivalence on both sides of an overlap,
on invariant open shrinks, with the actual overlap stabilizer and
actual group inclusions (transport by (g) on the target side). -/
theorem exists_nativeOverlapEquivariantSmoothEquivalence
    {η : SymplecticForm E M} (hμ : IsMomentMap ψ η μ)
    [Finite ↥(ψ.stabilizer p₁)]
    (hu₀ : u₀ ∈ S₁.disk) (hv₀ : v₀ ∈ S₂.disk)
    (hg : ψ.action g (S₁.param u₀) = S₂.param v₀) :
    let J := ψ.stabilizer (S₁.param u₀)
    ∃ (l : J →* ψ.stabilizer p₁) (r : J →* ψ.stabilizer p₂),
      Function.Injective l ∧ Function.Injective r ∧
      (∀ h : J, (l h).val = h.val ∧ (r h).val = g * h.val * g⁻¹) ∧
      ∃ T : NativeOverlapSmoothEquivalence S₁ S₂ g u₀ v₀,
        (∀ h : J, MapsTo (S₁.linear (l h)) T.map.source T.map.source) ∧
        (∀ h : J, MapsTo (S₂.linear (r h)) T.map.target T.map.target) ∧
        (∀ h : J, ∀ u ∈ T.map.source, T.map (S₁.linear (l h) u) = S₂.linear (r h) (T.map u)) ∧
        ∀ h : J, ∀ v ∈ T.map.target, T.map.symm (S₂.linear (r h) v) = S₁.linear (l h) (T.map.symm v) := by
  dsimp only
  let J := ψ.stabilizer (S₁.param u₀)
  obtain ⟨l,r,hl,hr,hj,Q,_,hQEq⟩ :=
    exists_nativeOverlapEquivariantLiftPatch S₁ S₂ hμ u₀ hu₀ v₀ hv₀ g hg
  have hh : ψ.action g⁻¹ (S₂.param v₀) = S₁.param u₀ := by
    rw [← hg,← ψ.mul,inv_mul_cancel,ψ.one]
  obtain ⟨R⟩ := exists_nativeOverlapLiftPatch S₂ S₁ hμ v₀ hv₀ u₀ hu₀ g⁻¹ hh
  obtain ⟨T,hTQ,_⟩ := exists_nativeOverlapSmoothEquivalence_of_patches Q R hg
  letI : Finite ↥J := Finite.of_injective l hl
  let A := fun h : J ↦ S₁.linear (l h)
  let B := fun h : J ↦ S₂.linear (r h)
  have hMul (h k : J) (u : K₁) : A (h*k) u = A h (A k u) := by
    change S₁.linear (l (h*k)) u = _
    rw [map_mul]
    exact S₁.linear_mul (l h) (l k) u
  have hOne (u : K₁) : A 1 u = u := by
    change S₁.linear (l 1) u = u
    rw [map_one]
    exact S₁.linear_one u
  letI : MulAction J K₁ :=
    { smul := fun h u ↦ A h u
      one_smul := hOne
      mul_smul := hMul }
  letI : ContinuousConstSMul J K₁ := ⟨fun h ↦ (A h).continuous⟩
  have hFixed (h : J) : A h u₀ = u₀ := by
    have hp : S₁.param (A h u₀) = ψ.action (l h).val (S₁.param u₀) :=
      S₁.inverse_equivariant (l h) u₀ hu₀
    rw [(hj h).1] at hp
    exact S₁.param_injective (S₁.invariant (l h) hu₀) hu₀ (hp.trans h.property)
  obtain ⟨W,hWo,huW,hWsub,hWInv⟩ :=
    exists_open_invariant_core (G := J) u₀ T.map.source T.map.open_source T.source_center
  have hW (h : J) : MapsTo (A h) W W :=
    hWInv ⟨h,hFixed h⟩
  let e := T.map.restrOpen W hWo
  have hES : e.source ⊆ T.map.source := inter_subset_left
  have hET : e.target ⊆ T.map.target := inter_subset_left
  have hp : u₀ ∈ e.source := ⟨T.source_center,huW⟩
  have hcenter : e u₀ = v₀ := T.center
  have hq : v₀ ∈ e.target := hcenter ▸ e.map_source hp
  have hSI (h : J) : MapsTo (A h) e.source e.source := by
    intro u hu
    have hWU := hW h hu.2
    exact ⟨hWsub hWU,hWU⟩
  have hFE (h : J) (u : K₁) (hu : u ∈ e.source) : e (A h u) = B h (e u) := by
    change T.map (A h u) = B h (T.map u)
    have hf := hQEq h u (hTQ (hES hu))
    rw [T.forward]
    exact hf
  have hTI (h : J) : MapsTo (B h) e.target e.target := by
    intro v hv
    have hp' := e.map_target hv
    have hv' := e.map_source (hSI h hp')
    rwa [hFE h _ hp',e.right_inv hv] at hv'
  have hBE (h : J) (v : K₂) (hv : v ∈ e.target) :
      e.symm (B h v) = A h (e.symm v) := by
    have hu := e.map_target hv
    have he := hFE h (e.symm v) hu
    rw [e.right_inv hv] at he
    exact (congrArg e.symm he.symm).trans (e.left_inv (hSI h hu))
  refine ⟨l,r,hl,hr,hj,⟨e,hES.trans T.in_source,hET.trans T.in_target,hp,hq,
    T.forward,T.backward,hcenter,T.smooth_map.mono hES,T.smooth_inv.mono hET⟩,hSI,hTI,hFE,hBE⟩

end CannasHarness.Smooth.Ch24FiniteSlice
