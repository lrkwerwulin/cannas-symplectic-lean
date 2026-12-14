import CannasHarness.Chapter28ActualIntegerPhaseFiniteFibers
import CannasHarness.Chapter28ActualFullStabilizerMarkFromPeriodSpan
import CannasHarness.Chapter27ActualFullLineSpaceIntegerSpanning

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualClosedFullStabilizerFinitePhase
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27ActualClosureTorus
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualFullStabilizerMarkFromRange
open CannasHarness.Chapter28ActualFullStabilizerMarkFromPeriodSpan
open CannasHarness.Chapter28ActualIntegerPhaseFiniteFibers

variable {I N : Type} [Fintype I] [Fintype N]
local notation "T" => (I → Circle)
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance activeAtlas : ChartedSpace (CircleProductModel I) T := standardCircleProductChartedSpace I

/-- For any original *closed* H, an actual integer array with the true
full real line span gives precisely the identity component in the
unchanged subgroup topology. The finite-component issue is not
disposed of by identifying a real tangent space with H. -/
theorem actualIntegerArray_range_eq_full_stabilizer_identity_component
    (H : Subgroup G) (hClosed : IsClosed (H : Set G)) (a : I → N → ℤ)
    (hSpan : Submodule.span ℝ (range (fun i ↦ realIntegerLatticePoint (a i))) =
      fullRealLineSpace (actualTorusClosedLift H)) :
    ∃ f : T →* H, (∀ t : T, (f t).val = actualIntegerArrayMonomial a t) ∧
      Continuous f ∧ range f = connectedComponent (1 : H) := by
  let A := actualTorusClosedLift H
  let L := fullRealLineSpace A
  let Q := quotientFullLineImage A
  letI : DiscreteTopology Q :=
    (actual_full_line_quotient_closed_discrete A (actual_torus_lift_closed H hClosed)).2
  let ρ := actualIntegerArrayMonomial a
  have hρ : range ρ = actualTorusPeriodization '' (L : Set (N → ℝ)) := by
    rw [actualIntegerArrayMonomial_range,hSpan]
  have hρH (t : T) : ρ t ∈ H := by
    have ht : ρ t ∈ range ρ := mem_range_self t
    rw [hρ] at ht
    obtain ⟨x,hx,he⟩ := ht
    rw [← he]
    exact full_real_line_space_subset A hx
  let f : T →* H := ρ.codRestrict H hρH
  have hf : Continuous f :=
    (integerTorusHom_smooth (fun n i ↦ a i n)).continuous.subtype_mk _
  let K := ρ.range.comap H.subtype
  have hK : range f = (K : Set H) := by
    ext g
    constructor
    · rintro ⟨t,rfl⟩
      exact mem_range_self t
    · rintro ⟨t,ht⟩
      exact ⟨t,Subtype.ext ht⟩
  let p := actualFullLiftPeriodize H
  let q : A → Q := fun x ↦ ⟨L.mkQ x.val,⟨x.val,x.property,rfl⟩⟩
  have hq : Continuous q := (L.continuous_mkQ.comp continuous_subtype_val).subtype_mk _
  have hSat (x y : A) (hxy : q x = q y) : p x ∈ K ↔ p y ∈ K := by
    have hQ : L.mkQ x.val = L.mkQ y.val := congrArg Subtype.val hxy
    have hL : x.val-y.val ∈ L := (Submodule.Quotient.mk_eq_zero L).mp
      (by
        change L.mkQ (x.val-y.val) = 0
        rw [map_sub,hQ,sub_self])
    have hxyK : p x * (p y)⁻¹ ∈ K := by
      change actualTorusPeriodization x.val * (actualTorusPeriodization y.val)⁻¹ ∈ range ρ
      rw [← actualTorusPeriodization_neg,← actualTorusPeriodization_add,← sub_eq_add_neg,hρ]
      exact ⟨x.val-y.val,hL,rfl⟩
    exact ⟨fun hx ↦ by simpa [mul_assoc] using K.mul_mem (K.inv_mem hxyK) hx,
      fun hy ↦ by simpa [mul_assoc] using K.mul_mem hxyK hy⟩
  let U := p ⁻¹' (K : Set H)
  have hU : q ⁻¹' (q '' U) = U := by
    ext x
    exact ⟨fun ⟨y,hy,hyx⟩ ↦ (hSat y x hyx).mp hy, fun hx ↦ ⟨x,hx,rfl⟩⟩
  have hUO : IsOpen U := hU ▸ (isOpen_discrete (q '' U)).preimage hq
  obtain ⟨hpO,hpS⟩ := actualFullLiftPeriodize_open_surjective H
  have hpU : p '' U = (K : Set H) := image_preimage_eq _ hpS
  have hKO : IsOpen (K : Set H) := hpU ▸ hpO U hUO
  have hKC : IsClosed (K : Set H) := hK ▸ (isCompact_range hf).isClosed
  have hCC : range f = connectedComponent (1 : H) := by
    apply Subset.antisymm
    · exact (isConnected_range hf).subset_connectedComponent ⟨1,map_one f⟩
    · rw [hK]
      exact (show IsClopen (K : Set H) from ⟨hKC,hKO⟩).connectedComponent_subset K.one_mem
  exact ⟨f,fun _ ↦ rfl,hf,hCC⟩

omit [Fintype I] in
/-- The true full-line integer array comes from the actual closed
lift containing the period lattice. Its dimension is the actual real
full-line dimension. It parametrizes the literal identity component
with finite fibers, without an ambient saturated complement. -/
theorem exists_actualClosedFullStabilizer_finite_phase
    (H : Subgroup G) (hClosed : IsClosed (H : Set G)) :
    ∃ (k : ℕ) (a : Fin k → N → ℤ) (f : (Fin k → Circle) →* H),
      k = finrank ℝ (fullRealLineSpace (actualTorusClosedLift H)) ∧
      LinearIndependent ℝ (fun i ↦ realIntegerLatticePoint (a i)) ∧
      (∀ t : Fin k → Circle,(f t).val = actualIntegerArrayMonomial a t) ∧
      Continuous f ∧ range f = connectedComponent (1 : H) ∧
      ∀ g : H, (f ⁻¹' {g}).Finite := by
  let A := actualTorusClosedLift H
  have hInt (z : N → ℤ) : realIntegerLatticePoint z ∈ A := by
    change actualTorusPeriodization (realIntegerLatticePoint z) ∈ H
    rw [actualTorusPeriodization_integer]
    exact H.one_mem
  obtain ⟨k,a,hDim,-,hInd,hSpan⟩ :=
    actual_closed_lift_has_integer_basis_family A (actual_torus_lift_closed H hClosed) hInt
  obtain ⟨f,he,hcont,hRange⟩ :=
    actualIntegerArray_range_eq_full_stabilizer_identity_component H hClosed a hSpan
  refine ⟨k,a,f,hDim,hInd,he,hcont,hRange,fun g ↦ ?_⟩
  apply (actualIntegerArrayMonomial_finite_fibers a hInd g.val).subset
  intro t ht
  change f t = g at ht
  change actualIntegerArrayMonomial a t = g.val
  rw [← he,ht]

omit [Fintype I] in
/-- Connectedness concerns the full original subgroup, not just the
chosen phase image. Under that hypothesis the actual finite-to-one map
is onto the entire original subgroup. -/
theorem exists_actualConnectedFullStabilizer_finite_phase
    (H : Subgroup G) (hClosed : IsClosed (H : Set G)) (hConn : IsConnected (H : Set G)) :
    ∃ (k : ℕ) (a : Fin k → N → ℤ) (f : (Fin k → Circle) →* H),
      k = finrank ℝ (fullRealLineSpace (actualTorusClosedLift H)) ∧
      LinearIndependent ℝ (fun i ↦ realIntegerLatticePoint (a i)) ∧
      (∀ t : Fin k → Circle,(f t).val = actualIntegerArrayMonomial a t) ∧
      Continuous f ∧ Surjective f ∧ ∀ g : H, (f ⁻¹' {g}).Finite := by
  letI : ConnectedSpace H := isConnected_iff_connectedSpace.mp hConn
  obtain ⟨k,a,f,hDim,hInd,hf,hcont,hRange,hFin⟩ := exists_actualClosedFullStabilizer_finite_phase H hClosed
  refine ⟨k,a,f,hDim,hInd,hf,hcont,?_,hFin⟩
  rw [← range_eq_univ,hRange]
  exact Subset.antisymm (subset_univ _) (isPreconnected_univ.subset_connectedComponent (mem_univ _))

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M]

omit [Fintype I] in
/-- The raw original smooth action supplies the closedness. The range
here is expressly the identity component of its actual stabilizer. -/
theorem exists_actualOriginalStabilizer_finite_phase
    (ψ : SmoothAction D G E M) (p : M) :
    ∃ (k : ℕ) (a : Fin k → N → ℤ) (f : (Fin k → Circle) →* ψ.stabilizer p),
      k = finrank ℝ (fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p))) ∧
      LinearIndependent ℝ (fun i ↦ realIntegerLatticePoint (a i)) ∧
      (∀ t : Fin k → Circle,(f t).val = actualIntegerArrayMonomial a t) ∧
      Continuous f ∧ range f = connectedComponent (1 : ψ.stabilizer p) ∧
      ∀ g : ψ.stabilizer p, (f ⁻¹' {g}).Finite :=
  exists_actualClosedFullStabilizer_finite_phase (ψ.stabilizer p) (actualSmoothStockStabilizer_isClosed ψ p)

#print axioms actualIntegerArray_range_eq_full_stabilizer_identity_component
#print axioms exists_actualClosedFullStabilizer_finite_phase
#print axioms exists_actualConnectedFullStabilizer_finite_phase
#print axioms exists_actualOriginalStabilizer_finite_phase
end CannasHarness.Chapter28ActualClosedFullStabilizerFinitePhase
