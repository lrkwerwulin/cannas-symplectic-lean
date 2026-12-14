import CannasHarness.Chapter28ActualFullStabilizerMarkFromRange
import CannasHarness.Chapter28ActualStockIntegerPeriodIntertwiner
import CannasHarness.Chapter27ActualCirclePeriodizationSubgroup
import CannasHarness.Chapter27ClosedSubgroupQuotientDiscrete

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped Manifold ContDiff Topology BigOperators
namespace CannasHarness.Chapter28ActualFullStabilizerMarkFromPeriodSpan
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockIntegerPeriodIntertwiner
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalBookMarkInputs
open CannasHarness.Chapter28ActualFullStabilizerMarkFromRange

variable {N I J : Type} [Fintype N] [Fintype I]
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "C" => (I → Circle)
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N

/-- Exactly the physical realifications of the active columns of
the chosen honest ambient integral basis. -/
def actualActiveAmbientPeriodSpan (B : Basis (I ⊕ J) ℤ (N → ℤ)) : Submodule ℝ (N → ℝ) :=
  Submodule.span ℝ (range (fun i : I ↦ realIntegerLatticePoint (B (Sum.inl i))))

/-- The actual normalized map evaluates on genuine physical columns,
with the same (2π) encoded in both stock periodizations. -/
theorem actualActiveDiskMonomial_periodize_columns
    (B : Basis (I ⊕ J) ℤ (N → ℤ)) (u : I → ℝ) :
    actualMarkedActiveDiskMonomial B (actualTorusPeriodization u) =
      actualTorusPeriodization (∑ i : I, u i • realIntegerLatticePoint (B (Sum.inl i))) := by
  let A : N → I → ℤ := fun n i ↦ B (Sum.inl i) n
  have h : actualRealPeriodMatrix A u = ∑ i : I, u i • realIntegerLatticePoint (B (Sum.inl i)) := by
    funext n
    simp only [actualRealPeriodMatrix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    change (B (Sum.inl i) n : ℝ) * u i = u i * (B (Sum.inl i) n : ℝ)
    exact mul_comm _ _
  change integerTorusHom A (actualTorusPeriodization u) = _
  rw [← h]
  simpa only [one_smul] using actualIntegerTorusHom_periodLine A u 1

/-- The range of the actual active monomial is exactly the
period-one image of the actual real ambient active span. -/
theorem actualActiveDiskMonomial_range_eq_period_span (B : Basis (I ⊕ J) ℤ (N → ℤ)) :
    range (actualMarkedActiveDiskMonomial B) =
      actualTorusPeriodization '' (actualActiveAmbientPeriodSpan B : Set (N → ℝ)) := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    choose u hu using (fun i : I ↦ periodOneCircle_surjective_open.1 (t i))
    have ht : actualTorusPeriodization u = t := funext hu
    refine ⟨(∑ i : I, u i • realIntegerLatticePoint (B (Sum.inl i))),?_,?_⟩
    · exact (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨u,rfl⟩
    · rw [← ht,actualActiveDiskMonomial_periodize_columns]
  · rintro ⟨x,hx,rfl⟩
    have hs : x ∈ Submodule.span ℝ (range (fun i : I ↦ realIntegerLatticePoint (B (Sum.inl i)))) := hx
    obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hs
    refine ⟨actualTorusPeriodization u,?_⟩
    rw [actualActiveDiskMonomial_periodize_columns,hu]

/-- The original period-one map restricted to the actual ambient lift.
This uses the original subgroup topology on both sides. -/
def actualFullLiftPeriodize (H : Subgroup G) : actualTorusClosedLift H → H :=
  fun x ↦ ⟨actualTorusPeriodization x.val,x.property⟩

omit [Fintype N] in
theorem actualFullLiftPeriodize_open_surjective (H : Subgroup G) :
    IsOpenMap (actualFullLiftPeriodize H) ∧ Surjective (actualFullLiftPeriodize H) := by
  constructor
  · intro V hV
    obtain ⟨U,hU,hUV⟩ := isOpen_induced_iff.mp hV
    have hEq : actualFullLiftPeriodize H '' V =
        (Subtype.val : H → G) ⁻¹' (actualTorusPeriodization '' U) := by
      ext g
      constructor
      · rintro ⟨x,hx,hxg⟩
        have hxU : x.val ∈ U := by rwa [← hUV] at hx
        exact ⟨x.val,hxU,congrArg Subtype.val hxg⟩
      · rintro ⟨x,hx,he⟩
        have hxH : x ∈ actualTorusClosedLift H := by
          change actualTorusPeriodization x ∈ H
          rw [show actualTorusPeriodization x = g.val from he]
          exact g.property
        refine ⟨⟨x,hxH⟩,?_,Subtype.ext he⟩
        rw [← hUV]
        exact hx
    rw [hEq]
    exact (actualTorusPeriodization_open U hU).preimage continuous_subtype_val
  · intro g
    choose u hu using (fun i : N ↦ periodOneCircle_surjective_open.1 (g.val i))
    have he : actualTorusPeriodization u = g.val := funext hu
    have hm : u ∈ actualTorusClosedLift H := by
      change actualTorusPeriodization u ∈ H
      rw [he]
      exact g.property
    exact ⟨⟨u,hm⟩,Subtype.ext he⟩

/-- For a literal mark the active monomial has the whole actual phase
range on a closed connected H once its period span is the entire real
line space. The inverse image of the active range is saturated for
the discrete lift quotient; the range is independently compact. -/
theorem actualActiveDiskMonomial_range_eq_connected_full_subgroup
    (H : Subgroup G) (hClosed : IsClosed (H : Set G)) (hConnected : IsConnected (H : Set G))
    (B : Basis (I ⊕ J) ℤ (N → ℤ))
    (hLine : actualActiveAmbientPeriodSpan B = fullRealLineSpace (actualTorusClosedLift H)) :
    range (actualMarkedActiveDiskMonomial B) = (H : Set G) := by
  let A := actualTorusClosedLift H
  let L := fullRealLineSpace A
  let Q := quotientFullLineImage A
  letI : DiscreteTopology Q :=
    (actual_full_line_quotient_closed_discrete A (actual_torus_lift_closed H hClosed)).2
  let ρ := actualMarkedActiveDiskMonomial B
  let K := ρ.range.comap H.subtype
  let p := actualFullLiftPeriodize H
  let q : A → Q := fun x ↦ ⟨L.mkQ x.val,⟨x.val,x.property,rfl⟩⟩
  have hq : Continuous q := (L.continuous_mkQ.comp continuous_subtype_val).subtype_mk _
  have hR : range ρ = actualTorusPeriodization '' (L : Set (N → ℝ)) :=
    (actualActiveDiskMonomial_range_eq_period_span B).trans (congrArg
      (fun S : Submodule ℝ (N → ℝ) ↦ actualTorusPeriodization '' (S : Set (N → ℝ))) hLine)
  have hSat (a b : A) (hab : q a = q b) : p a ∈ K ↔ p b ∈ K := by
    have he : L.mkQ a.val = L.mkQ b.val := congrArg Subtype.val hab
    have hL : a.val-b.val ∈ L := (Submodule.Quotient.mk_eq_zero L).mp
      (by
        change L.mkQ (a.val-b.val) = 0
        rw [map_sub,he,sub_self])
    have hDiff : p a * (p b)⁻¹ ∈ K := by
      change actualTorusPeriodization a.val * (actualTorusPeriodization b.val)⁻¹ ∈ range ρ
      rw [← actualTorusPeriodization_neg,← actualTorusPeriodization_add,← sub_eq_add_neg,hR]
      exact ⟨a.val-b.val,hL,rfl⟩
    constructor
    · intro ha
      have hk := K.mul_mem (K.inv_mem hDiff) ha
      simpa [mul_assoc] using hk
    · intro hb
      have hk := K.mul_mem hDiff hb
      simpa [mul_assoc] using hk
  let T := p ⁻¹' (K : Set H)
  have hT : q ⁻¹' (q '' T) = T := by
    ext a
    constructor
    · rintro ⟨b,hb,hba⟩
      exact (hSat b a hba).mp hb
    · intro ha
      exact ⟨a,ha,rfl⟩
  have hTO : IsOpen T := hT ▸ (isOpen_discrete (q '' T)).preimage hq
  obtain ⟨hpOpen,hpSurj⟩ := actualFullLiftPeriodize_open_surjective H
  have hKO : IsOpen (K : Set H) := by
    have hpT : p '' T = (K : Set H) := image_preimage_eq _ hpSurj
    exact hpT ▸ hpOpen T hTO
  have hKC : IsClosed (K : Set H) :=
    (isCompact_range (actualMarkedActiveDiskMonomial_contMDiff B).continuous).isClosed.preimage
      continuous_subtype_val
  letI : ConnectedSpace H := isConnected_iff_connectedSpace.mp hConnected
  have hKU : (K : Set H) = univ := IsClopen.eq_univ ⟨hKC,hKO⟩ ⟨1,K.one_mem⟩
  apply Subset.antisymm
  · intro g hg
    rw [hR] at hg
    obtain ⟨u,hu,rfl⟩ := hg
    exact full_real_line_space_subset A hu
  · intro g hg
    let z : H := ⟨g,hg⟩
    have hz : z ∈ (K : Set H) := hKU.symm ▸ mem_univ z
    exact hz

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M]

/-- Original smooth-action input of the comparison: no given character
equivalence and no abstract stabilizer factorization. Connectedness
and the correct ambient active span remain actual geometric inputs. -/
theorem actualInitialFullStockMark_of_connected_periodSpan [DecidableEq I]
    (ψ : SmoothAction D G E M) (p : M) (B : Basis (I ⊕ J) ℤ (N → ℤ))
    (hConnected : IsConnected (ψ.stabilizer p : Set G))
    (hLine : actualActiveAmbientPeriodSpan B =
      fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p))) :
    ActualInitialFullStockMark ψ p := by
  exact actualInitialFullStockMark_of_exact_range ψ p B
    (actualActiveDiskMonomial_range_eq_connected_full_subgroup (ψ.stabilizer p)
      (actualSmoothStockStabilizer_isClosed ψ p) hConnected B hLine)

#print axioms actualActiveDiskMonomial_periodize_columns
#print axioms actualActiveDiskMonomial_range_eq_period_span
#print axioms actualFullLiftPeriodize_open_surjective
#print axioms actualActiveDiskMonomial_range_eq_connected_full_subgroup
#print axioms actualInitialFullStockMark_of_connected_periodSpan
end CannasHarness.Chapter28ActualFullStabilizerMarkFromPeriodSpan
