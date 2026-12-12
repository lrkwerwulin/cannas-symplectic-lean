import CannasHarness.Chapter28ActualStabilizerChartTangent
import CannasHarness.NativeStabilizerContinuous
import Mathlib.Order.ModularLattice

/-! Genuine H-invariant transverse submanifold through an arbitrary
original Hamiltonian torus-orbit point. The map is the actual inverse
of the constructed Bochner chart restricted to its actual tangent
complement. This does NOT assert an associated-bundle orbit tube. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualStabilizerChartTangent
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I" => 𝓘(ℝ,E)
variable (ψ : SmoothAction D G E M) (p : M)

/-- An actual original-manifold chart cutting out a smooth transverse
slice with literal native tangent N. No quotient/tube equivalence is
hidden in this record. H has only its native subgroup topology. -/
structure ActualStabilizerTransverseChart (L N : Submodule ℝ E) where
  complement : IsCompl L N
  tangent_invariant : ∀ h : ↥(ψ.stabilizer p), ∀ v ∈ N, stabilizerRepresentation ψ p h v ∈ N
  chart : OpenPartialHomeomorph M E
  center_source : p ∈ chart.source
  center : chart p = 0
  inverse_center : chart.symm 0 = p
  smooth : ContMDiffOn I I ∞ chart chart.source
  inverse_smooth : ContMDiffOn I I ∞ chart.symm chart.target
  source_invariant : ∀ h : ↥(ψ.stabilizer p), ∀ q : M,
    ψ.action h.val q ∈ chart.source ↔ q ∈ chart.source
  linearizes : ∀ h : ↥(ψ.stabilizer p), ∀ q ∈ chart.source,
    chart (ψ.action h.val q) = stabilizerRepresentation ψ p h (chart q)
  chart_jet : mfderiv I I chart p = ContinuousLinearMap.id ℝ E
  inverse_jet : mfderiv I I chart.symm 0 = ContinuousLinearMap.id ℝ E
  slice_domain_open : IsOpen {v : N | v.val ∈ chart.target}
  slice_domain_zero : (0 : N).val ∈ chart.target
  slice_smooth : ContMDiffOn 𝓘(ℝ,N) I ∞ (fun v : N ↦ chart.symm v.val)
    {v : N | v.val ∈ chart.target}
  slice_native_derivative :
    mfderiv 𝓘(ℝ,N) I (fun v : N ↦ chart.symm v.val) 0 = N.subtypeL
  native_transverse : IsCompl L
    (mfderiv 𝓘(ℝ,N) I (fun v : N ↦ chart.symm v.val) 0).toLinearMap.range
  slice_image : (fun v : N ↦ chart.symm v.val) '' {v : N | v.val ∈ chart.target} =
    {q : M | q ∈ chart.source ∧ chart q ∈ N}
  slice_equivariant : ∀ h : ↥(ψ.stabilizer p), ∀ v : N, v.val ∈ chart.target →
    ∃ w : N, w.val = stabilizerRepresentation ψ p h v.val ∧ w.val ∈ chart.target ∧
      chart.symm w.val = ψ.action h.val (chart.symm v.val)
  slice_coordinates : ∀ v : N, v.val ∈ chart.target → chart (chart.symm v.val) = v.val
  slice_injective : InjOn (fun v : N ↦ chart.symm v.val) {v : N | v.val ∈ chart.target}
  slice_locus_invariant : ∀ h : ↥(ψ.stabilizer p), ∀ q : M,
    (ψ.action h.val q ∈ chart.source ∧ chart (ψ.action h.val q) ∈ N) ↔
      (q ∈ chart.source ∧ chart q ∈ N)

/-- For an invariant linear complement, the ACTUALLY CONSTRUCTED chart
supplies the actual smooth transverse parametrization and its true
native derivative, including same-source H-invariance. -/
theorem exists_actual_stabilizer_transverse_chart (L N : Submodule ℝ E)
    (hCompl : IsCompl L N)
    (hN : ∀ h : ↥(ψ.stabilizer p), ∀ v ∈ N, stabilizerRepresentation ψ p h v ∈ N) :
    Nonempty (ActualStabilizerTransverseChart ψ p L N) := by
  obtain ⟨e,hp,h0,hF,hI,hInv,hEq,hDe,hDi⟩ :=
    exists_native_normalized_stabilizer_bochner_chart ψ p
  have h0t : (0 : E) ∈ e.target := by rw [← h0]; exact e.map_source hp
  have hi0 : e.symm 0 = p := by rw [← h0]; exact e.left_inv hp
  have hNIff (h : ↥(ψ.stabilizer p)) (x : E) :
      stabilizerRepresentation ψ p h x ∈ N ↔ x ∈ N := by
    refine ⟨fun hx ↦ ?_,hN h x⟩
    have hh := hN h⁻¹ (stabilizerRepresentation ψ p h x) hx
    have hCancel : stabilizerRepresentation ψ p h⁻¹ (stabilizerRepresentation ψ p h x) = x := by
      have hh : stabilizerRepresentation ψ p (h⁻¹*h) x =
          stabilizerRepresentation ψ p h⁻¹ (stabilizerRepresentation ψ p h x) :=
        congrArg (fun f : E ≃L[ℝ] E ↦ f x) (map_mul (stabilizerRepresentation ψ p) h⁻¹ h)
      rw [inv_mul_cancel,map_one] at hh
      exact hh.symm
    rwa [hCancel] at hh
  have hσD : mfderiv 𝓘(ℝ,N) I (fun v : N ↦ e.symm v.val) 0 = N.subtypeL := by
    have heD : MDifferentiableAt I I e.symm 0 :=
      ((hI 0 h0t).contMDiffAt (e.open_target.mem_nhds h0t)).mdifferentiableAt (by simp)
    have hsD : MDifferentiableAt 𝓘(ℝ,N) I (fun v : N ↦ v.val) 0 := N.subtypeL.differentiableAt.mdifferentiableAt
    have hd := mfderiv_comp (0 : N) heD hsD
    change (mfderiv 𝓘(ℝ,N) I (fun v : N ↦ e.symm v.val) 0 : N →L[ℝ] E) =
      (mfderiv I I e.symm 0 : E →L[ℝ] E).comp (mfderiv 𝓘(ℝ,N) I N.subtypeL 0 : N →L[ℝ] E) at hd
    erw [hDi,mfderiv_eq_fderiv,N.subtypeL.fderiv,ContinuousLinearMap.id_comp] at hd
    exact hd
  have hRange : (mfderiv 𝓘(ℝ,N) I (fun v : N ↦ e.symm v.val) 0).toLinearMap.range = N := by
    rw [hσD]
    exact Submodule.range_subtype N
  refine ⟨{
    complement := hCompl
    tangent_invariant := hN
    chart := e
    center_source := hp
    center := h0
    inverse_center := hi0
    smooth := hF
    inverse_smooth := hI
    source_invariant := hInv
    linearizes := hEq
    chart_jet := hDe
    inverse_jet := hDi
    slice_domain_open := e.open_target.preimage N.subtypeL.continuous
    slice_domain_zero := h0t
    slice_smooth := hI.comp N.subtypeL.contDiff.contMDiff.contMDiffOn (fun _ hv ↦ hv)
    slice_native_derivative := hσD
    native_transverse := hRange.symm ▸ hCompl
    slice_image := ?_
    slice_equivariant := ?_
    slice_coordinates := fun _ hv ↦ e.right_inv hv
    slice_injective := ?_
    slice_locus_invariant := ?_ }⟩
  · ext q
    constructor
    · rintro ⟨v,hv,rfl⟩
      refine ⟨e.map_target hv,?_⟩
      rw [e.right_inv hv]
      exact v.property
    · rintro ⟨hq,hv⟩
      exact ⟨⟨e q,hv⟩,e.map_source hq,e.left_inv hq⟩
  · intro h v hv
    have hq : e.symm v.val ∈ e.source := e.map_target hv
    have hgq := (hInv h (e.symm v.val)).mpr hq
    let w : N := ⟨stabilizerRepresentation ψ p h v.val,hN h v.val v.property⟩
    have hw : e (ψ.action h.val (e.symm v.val)) = w.val := by
      rw [hEq h _ hq,e.right_inv hv]
    have hwt : w.val ∈ e.target := hw ▸ e.map_source hgq
    refine ⟨w,rfl,hwt,?_⟩
    rw [← hw,e.left_inv hgq]
  · intro v hv w hw h
    apply Subtype.ext
    exact e.symm.injOn hv hw h
  · intro h q
    constructor
    · rintro ⟨hs,hv⟩
      have hq := (hInv h q).mp hs
      refine ⟨hq,?_⟩
      rw [hEq h q hq] at hv
      exact (hNIff h (e q)).mp hv
    · rintro ⟨hq,hv⟩
      refine ⟨(hInv h q).mpr hq,?_⟩
      rw [hEq h q hq]
      exact hN h (e q) hv

section Hamiltonian
variable {D₀ E₀ G₀ : Type}
  [NormedAddCommGroup D₀] [NormedSpace ℝ D₀]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [Group G₀] [TopologicalSpace G₀] [ChartedSpace D₀ G₀]
  [LieGroup 𝓘(ℝ,D₀) ∞ G₀] [IsTopologicalGroup G₀] [CompactSpace G₀] [IsMulCommutative G₀]
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace E₀ M₀] [IsManifold 𝓘(ℝ,E₀) ∞ M₀] [T2Space M₀]
local notation "I₀" => 𝓘(ℝ,E₀)

/-- RAW ORIGINAL compact Hamiltonian commutative action at ANY orbit:
construct W and T from native action/moment derivatives, then a genuine
smooth H-invariant transverse slice with tangent exactly W+T. The
supplied inputs are the native symplectic and Hamiltonian identities,
NOT a linear complement, chart, slice, subgroup atlas or orbit tube. -/
theorem exists_actual_hamiltonian_stabilizer_transverse_slice
    (ψ₀ : SmoothAction D₀ G₀ E₀ M₀) (p₀ : M₀)
    (omega : M₀ → LinearMap.BilinForm ℝ E₀)
    (ha : (omega p₀).IsAlt) (hn : (omega p₀).Nondegenerate)
    (homega : ∀ (g : G₀) (v w : E₀), omega (ψ₀.action g p₀)
      (mfderiv I₀ I₀ (ψ₀.action g) p₀ v) (mfderiv I₀ I₀ (ψ₀.action g) p₀ w) = omega p₀ v w)
    (Hμ : D₀ → M₀ → ℝ)
    (hdμ : ∀ a, MDifferentiableAt I₀ 𝓘(ℝ,ℝ) (Hμ a) p₀)
    (hinv : ∀ a (g : G₀), Hμ a (ψ₀.action g p₀) = Hμ a p₀)
    (hHam : ∀ (a : D₀) (v : E₀), omega p₀ (mfderiv 𝓘(ℝ,D₀) I₀ (fun g : G₀ ↦ ψ₀.action g p₀) 1 a) v =
      mfderiv I₀ 𝓘(ℝ,ℝ) (Hμ a) p₀ v) :
    let L := (mfderiv 𝓘(ℝ,D₀) I₀ (fun g : G₀ ↦ ψ₀.action g p₀) 1).toLinearMap.range
    ∃ W T : Submodule ℝ E₀,
      L ⊔ W = (omega p₀).orthogonal L ∧ Disjoint L W ∧ ((omega p₀).restrict W).Nondegenerate ∧
      IsCompl T ((omega p₀).orthogonal L) ∧ T ≤ (omega p₀).orthogonal T ∧ T ≤ (omega p₀).orthogonal W ∧
      Nonempty (ActualStabilizerTransverseChart ψ₀ p₀ L (W ⊔ T)) := by
  letI : MulAction G₀ M₀ := ψ₀.toMulAction
  let L := (mfderiv 𝓘(ℝ,D₀) I₀ (fun g : G₀ ↦ ψ₀.action g p₀) 1).toLinearMap.range
  have hs : ContMDiff ((𝓘(ℝ,D₀)).prod I₀) I₀ 1 (fun z : G₀ × M₀ ↦ z.1 • z.2) := ψ₀.smooth.of_le (by simp)
  obtain ⟨W,T,hLW,hDis,hW,hT,hTT,hTW,hWi,hTi⟩ :=
    CannasHarness.NativeStabilizerContinuous.exists_stabilizer_equivariant_slice
      I₀ 𝓘(ℝ,D₀) p₀ hs omega ha hn homega Hμ hdμ hinv hHam
  have hLW' : L ⊔ W = (omega p₀).orthogonal L := hLW
  have hComp : IsCompl L (W ⊔ T) :=
    hDis.isCompl_sup_right_of_isCompl_sup_left (by rw [hLW]; exact hT.symm)
  have hN (h : ↥(ψ₀.stabilizer p₀)) (v : E₀) (hv : v ∈ W ⊔ T) :
      stabilizerRepresentation ψ₀ p₀ h v ∈ W ⊔ T := by
    obtain ⟨w,hw,t,ht,rfl⟩ := Submodule.mem_sup.mp hv
    exact Submodule.mem_sup.mpr ⟨stabilizerRepresentation ψ₀ p₀ h w,hWi h w hw,
      stabilizerRepresentation ψ₀ p₀ h t,hTi h t ht,(map_add _ _ _).symm⟩
  exact ⟨W,T,hLW',hDis,hW,hT,hTT,hTW,exists_actual_stabilizer_transverse_chart ψ₀ p₀ L (W ⊔ T) hComp hN⟩

end Hamiltonian
end CannasHarness.Chapter28ActualStabilizerTransverseSlice
