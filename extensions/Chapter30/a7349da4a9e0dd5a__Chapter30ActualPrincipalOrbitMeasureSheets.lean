import CannasHarness.Chapter30ActualFiniteKernelPushforward
import CannasHarness.Chapter30ActualFiniteIsotropyNeighborhood
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Restrict

/-! Actual finite sheets on the free principal locus.  An invariant
measure on the source is not redefined sheet by sheet: the single
normalized pushforward restricts to the actual one-sheet pushforward
on every such open, with agreement on their overlaps. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
noncomputable section
open Set Function TopologicalSpace Topology MeasureTheory
open scoped ENNReal
namespace CannasHarness.Smooth.Ch30ActualEffectiveLinearModel
open Ch30ActualLiteralSliceIsotropy

variable {K T Q : Type*} [Group K] [MulAction K T]
  [TopologicalSpace T] [TopologicalSpace Q]
  [MeasurableSpace T] [BorelSpace T] [MeasurableSpace Q] [BorelSpace Q]

theorem actual_principal_orbit_pushforward_is_conull
    (p : T→Q) (hp : Continuous p) (ho : IsOpenMap p) (hsurj : Surjective p)
    (hF : ∀ u v,p u=p v ↔ u∈MulAction.orbit K v) (R : Set T)
    (hR : IsOpen R) (hd : Dense R) (hInv : ∀ a : K,∀ x∈R,a•x∈R)
    (σ : Measure T) (hNull : σ Rᶜ=0) :
    p ⁻¹' (p '' R)=R ∧ IsOpen (p '' R) ∧ Dense (p '' R) ∧ (Measure.map p σ) (p '' R)ᶜ=0 := by
  have hExact : p ⁻¹' (p '' R)=R := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      obtain ⟨a,rfl⟩ := (hF x y).mp he.symm
      exact hInv a y hy
    · exact fun h=>⟨x,h,rfl⟩
  refine ⟨hExact,ho _ hR,hsurj.denseRange.dense_image hp hd,?_⟩
  rw [Measure.map_apply hp.measurable (ho _ hR).measurableSet.compl,preimage_compl,hExact,hNull]

section FiniteSheets
variable [Finite K] [ContinuousConstSMul K T]

omit [TopologicalSpace Q] [MeasurableSpace T] [BorelSpace T] [MeasurableSpace Q] [BorelSpace Q] in
theorem actual_finite_orbit_separated_sheet [T2Space T]
    (p : T→Q) (hF : ∀ u v,p u=p v ↔ u∈MulAction.orbit K v)
    (R : Opens T) (x : T) (hx : x∈R) (hfree : ∀ a : K,a•x=x → a=1) :
    ∃ U : Opens T,x∈U ∧ (U:Set T)⊆R ∧ InjOn p U ∧
      Pairwise (Disjoint on (fun a : K=>(fun y : T=>a•y) '' (U:Set T))) := by
  obtain ⟨A,hA⟩ := exists_actual_finite_isotropy_neighborhood_within (H:=K) x R hx
  let U := A.carrier
  have hD (a : K) (ha : a≠1) :
      Disjoint ((fun y : T=>a•y) '' (U:Set T)) U :=
    A.disjoint_translate a (fun h=>ha (hfree a (MulAction.mem_stabilizer_iff.mp h)))
  refine ⟨U,A.center_mem,hA,?_,?_⟩
  · intro y hy z hz h
    obtain ⟨a,ha⟩ := (hF y z).mp h
    by_cases he : a=1
    · simpa only [he,one_smul] using ha.symm
    · exact (Set.disjoint_left.mp (hD a he) ⟨z,hz,ha⟩ hy).elim
  · intro a b hne
    apply Set.disjoint_left.mpr
    rintro y ⟨u,hu,heu⟩ ⟨v,hv,hev⟩
    apply Set.disjoint_left.mp (hD (b⁻¹*a) (fun h=>hne (inv_mul_eq_one.mp h).symm)) _ hv
    refine ⟨u,hu,?_⟩
    change (b⁻¹*a)•u=v
    change a•u=y at heu
    change b•v=y at hev
    rw [mul_smul,heu,←hev,inv_smul_smul]

/-- Equality of actual restrictions of measures, not merely the
pointwise degree of a quotient. No homeomorphism or chosen sheet
normalization is postulated. -/
theorem actual_finite_orbit_normalized_pushforward_one_sheet
    (p : T→Q) (hp : Continuous p) (ho : IsOpenMap p)
    (hF : ∀ u v,p u=p v ↔ u∈MulAction.orbit K v)
    (σ : Measure T) (hInv : ∀ (a : K) (A : Set T),σ ((fun y : T=>a•y) '' A)=σ A)
    (U : Opens T) (hD : Pairwise (Disjoint on (fun a : K=>(fun y : T=>a•y) '' (U:Set T)))) :
    (actualFiniteChartPushforward K p σ).restrict (p '' U) =
      Measure.map p (σ.restrict U) := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  ext A hA
  let B := A ∩ p '' (U:Set T)
  have hB : MeasurableSet B := hA.inter (ho _ U.isOpen).measurableSet
  let S : Set T := p ⁻¹' A ∩ U
  have hS : MeasurableSet S := (hp.measurable hA).inter U.isOpen.measurableSet
  let V (a : K) := (fun y : T=>a•y) '' S
  have hV (a : K) : MeasurableSet (V a) :=
    (Homeomorph.smul a).toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hS
  have hVD : Pairwise (Disjoint on V) := fun a b hab=>
    (hD hab).mono (image_mono inter_subset_right) (image_mono inter_subset_right)
  have hUnion : (⋃ a,V a)=p ⁻¹' B := by
    ext y
    constructor
    · intro hy
      obtain ⟨a,u,hu,huY⟩ := mem_iUnion.mp hy
      have hpu : p y=p u := (hF _ _).mpr ⟨a,huY⟩
      exact ⟨hpu.symm ▸ hu.1,⟨u,hu.2,hpu.symm⟩⟩
    · rintro ⟨hy,u,hu,huy⟩
      obtain ⟨a,ha⟩ := (hF _ _).mp huy.symm
      have huA : p u∈A := by rw [huy]; exact hy
      exact mem_iUnion.mpr ⟨a,⟨u,⟨huA,hu⟩,ha⟩⟩
  have hCount : σ (p ⁻¹' B)=(Nat.card K : ℝ≥0∞)*σ S := by
    rw [←hUnion,measure_iUnion hVD hV]
    simp only [V,hInv,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Nat.card_eq_fintype_card]
  have h0 : (Nat.card K : ℝ≥0∞)≠0 := by exact_mod_cast Nat.ne_of_gt (Nat.card_pos (α:=K))
  rw [Measure.restrict_apply hA,actualFiniteChartPushforward,Measure.smul_apply,
    Measure.map_apply hp.measurable hB,Measure.map_apply hp.measurable hA,
    Measure.restrict_apply (hp.measurable hA)]
  change (Nat.card K : ℝ≥0∞)⁻¹*σ (p ⁻¹' B)=σ S
  rw [hCount,←mul_assoc,ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _),one_mul]

/-- For any two genuine choices of sheets in this quotient chart,
the associated one-sheet pushforwards agree on the actual common
open image. This follows from an already constructed single measure. -/
theorem actual_finite_orbit_one_sheet_pushforwards_agree
    (p : T→Q) (hp : Continuous p) (ho : IsOpenMap p)
    (hF : ∀ u v,p u=p v ↔ u∈MulAction.orbit K v)
    (σ : Measure T) (hInv : ∀ (a : K) (A : Set T),σ ((fun y : T=>a•y) '' A)=σ A)
    (U V : Opens T)
    (hU : Pairwise (Disjoint on (fun a : K=>(fun y : T=>a•y) '' (U:Set T))))
    (hV : Pairwise (Disjoint on (fun a : K=>(fun y : T=>a•y) '' (V:Set T)))) :
    (Measure.map p (σ.restrict U)).restrict (p '' V)=
      (Measure.map p (σ.restrict V)).restrict (p '' U) := by
  rw [←actual_finite_orbit_normalized_pushforward_one_sheet p hp ho hF σ hInv U hU,
    ←actual_finite_orbit_normalized_pushforward_one_sheet p hp ho hF σ hInv V hV,
    Measure.restrict_restrict (ho _ V.isOpen).measurableSet,
    Measure.restrict_restrict (ho _ U.isOpen).measurableSet,inter_comm]

end FiniteSheets

#print axioms actual_principal_orbit_pushforward_is_conull
#print axioms actual_finite_orbit_separated_sheet
#print axioms actual_finite_orbit_normalized_pushforward_one_sheet
#print axioms actual_finite_orbit_one_sheet_pushforwards_agree
end CannasHarness.Smooth.Ch30ActualEffectiveLinearModel
