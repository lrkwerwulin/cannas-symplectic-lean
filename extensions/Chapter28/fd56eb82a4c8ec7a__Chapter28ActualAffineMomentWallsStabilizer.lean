import CannasHarness.Chapter28ActualAffineOrbitStabilizer

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualAffineMomentWallsStabilizer
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualAffineOrbitStabilizer

variable {J N I K E M S Y : Type}
  [Fintype J] [Fintype N] [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "X" => (L×(Y×S))
local notation "P" => (I→Circle)
local instance stockAmbient : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockAngular : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockMixed : ChartedSpace (D×(Y×S)) X := prodChartedSpace D L (Y×S) (Y×S)

/-- The walls through the center that still contain the literal
nearby moment value. All periods use the stock period-one jet. -/
def actualAffineMomentWalls (R:Basis (I⊕J) ℝ (N→ℝ))
    (ctr m:Dɢ→L[ℝ]ℝ) : Set I :=
  {i | m (actualStockPeriodExponentialJet (R (Sum.inl i)))=
    ctr (actualStockPeriodExponentialJet (R (Sum.inl i)))}

omit [Fintype I] in
theorem actualStockAffineChart_wall_iff_zeroSlice
    (ψ:SmoothAction Dɢ G E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (H:Subgroup G) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
    (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (γ:ℝ) (hγ:γ≠0) (chart:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ μ)
    (x:X) (hx:x∈chart.nativeChart.source) (i:I) :
    i∈actualAffineMomentWalls R (μ (chart.nativeChart (1,0,0))) (μ (chart.nativeChart x)) ↔
      Ψ x.2.2 (κ i)=0 := by
  let v := actualStockPeriodExponentialJet (R (Sum.inl i))
  change μ (chart.nativeChart x) v=μ (chart.nativeChart (1,0,0)) v ↔ Ψ x.2.2 (κ i)=0
  rw [chart.affine x hx]
  simp only [add_apply, v, chart.linear_active, chart.tail_active, add_zero]
  constructor
  · intro h
    have hz := add_left_cancel (h.trans (add_zero _).symm)
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp hz)).resolve_left hγ)
  · intro h
    simp [h]

/-- Exact stabilizer test for the actual phases of the original
stock torus. No nonzero-radius phase can fix the point. -/
theorem actualStockAffineChart_phase_mem_stabilizer_iff_walls
    (ψ:SmoothAction Dɢ G E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
    (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (hMark:∀a:I→Circle,(χ.symm (fun k↦a (κ.symm k))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (hPhase:∀(h:H)(w:S)(k:K),Ψ (ρ h w) k=(χ h k:ℂ)*Ψ w k)
    (γ:ℝ) (hγ:γ≠0) (chart:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ μ)
    (x:X) (hx:x∈chart.nativeChart.source) (a:P) :
    integerTorusHom (fun n i↦B (Sum.inl i) n) a∈ψ.stabilizer (chart.nativeChart x) ↔
      ∀i:I,i∉actualAffineMomentWalls R (μ (chart.nativeChart (1,0,0))) (μ (chart.nativeChart x)) →
        a i=1 := by
  let h : H := χ.symm (fun k↦a (κ.symm k))
  have hh : h.val=integerTorusHom (fun n i↦B (Sum.inl i) n) a := hMark a
  have hχ (k:K) : χ h k=a (κ.symm k) :=
    congrFun (χ.apply_symm_apply (fun k↦a (κ.symm k))) k
  rw [←hh,actualStockAffineChart_stabilizer_iff_character ψ μ H χ ρ Ψ κ B R hR hMark hPhase γ chart x hx]
  constructor
  · rintro ⟨b,hb,hfix⟩ i hi
    have he : b=h := Subtype.ext hb
    subst b
    have hv := hfix (κ i) (fun hzero↦hi
      ((actualStockAffineChart_wall_iff_zeroSlice ψ μ H ρ Ψ κ B R γ hγ chart x hx i).mpr hzero))
    rwa [hχ,κ.symm_apply_apply] at hv
  · intro ha
    refine ⟨h,rfl,?_⟩
    intro k hk
    rw [hχ]
    apply ha
    intro hi
    have h := (actualStockAffineChart_wall_iff_zeroSlice ψ μ H ρ Ψ κ B R γ hγ chart x hx (κ.symm k)).mp hi
    rw [κ.apply_symm_apply] at h
    exact hk h

/-- The original full stabilizer is exactly the product of the
marked phase axes corresponding to the walls through the actual
moment value, as an embedded subgroup of the SAME ambient torus.
This is a statement on the true chart target, not the model only. -/
theorem actualStockAffineChart_target_full_stabilizer_iff_walls
    (ψ:SmoothAction Dɢ G E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
    (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (hMark:∀a:I→Circle,(χ.symm (fun k↦a (κ.symm k))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (hPhase:∀(h:H)(w:S)(k:K),Ψ (ρ h w) k=(χ h k:ℂ)*Ψ w k)
    (γ:ℝ) (hγ:γ≠0) (chart:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ μ)
    (p:M) (hp:p∈chart.nativeChart.target) (g:G) :
    g∈ψ.stabilizer p ↔
      ∃a:P,g=integerTorusHom (fun n i↦B (Sum.inl i) n) a ∧
        ∀i:I,i∉actualAffineMomentWalls R (μ (chart.nativeChart (1,0,0))) (μ p) → a i=1 := by
  let x := chart.nativeChart.symm p
  have hx : x∈chart.nativeChart.source := chart.nativeChart.symm.map_source hp
  have he : chart.nativeChart x=p := chart.nativeChart.right_inv hp
  have hTest (a:P) := actualStockAffineChart_phase_mem_stabilizer_iff_walls ψ μ H χ ρ Ψ κ B R hR
    hMark hPhase γ hγ chart x hx a
  constructor
  · intro hg
    have hg' : g∈ψ.stabilizer (chart.nativeChart x) := he.symm ▸ hg
    obtain ⟨h,hh,_⟩ := (actualStockAffineChart_stabilizer_iff_character ψ μ H χ ρ Ψ κ B R hR
      hMark hPhase γ chart x hx g).mp hg'
    let a : P := fun i↦χ h (κ i)
    have hχ : (fun k↦a (κ.symm k))=χ h := funext (fun k↦
      congrArg (χ h) (κ.apply_symm_apply k))
    have ha := hMark a
    rw [hχ,χ.symm_apply_apply,hh] at ha
    refine ⟨a,ha,?_⟩
    rw [he] at hTest
    exact (hTest a).mp (ha ▸ hg)
  · rintro ⟨a,rfl,ha⟩
    rw [he] at hTest
    exact (hTest a).mpr ha

/-- One nonidentity phase on a marked primitive circle fixes an
actual nearby point if and only if that exact moment wall is
retained. This prevents a mere one-way stabilizer bound. -/
theorem actualStockAffineChart_primitivePhase_fixes_iff_wall [DecidableEq I]
    (ψ:SmoothAction Dɢ G E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
    (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (hMark:∀a:I→Circle,(χ.symm (fun k↦a (κ.symm k))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (hPhase:∀(h:H)(w:S)(k:K),Ψ (ρ h w) k=(χ h k:ℂ)*Ψ w k)
    (γ:ℝ) (hγ:γ≠0) (chart:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ μ)
    (p:M) (hp:p∈chart.nativeChart.target) (i:I) (a:Circle) (ha:a≠1) :
    integerTorusHom (fun n j↦B (Sum.inl j) n) (Pi.mulSingle i a)∈ψ.stabilizer p ↔
      i∈actualAffineMomentWalls R (μ (chart.nativeChart (1,0,0))) (μ p) := by
  let x := chart.nativeChart.symm p
  have hx : x∈chart.nativeChart.source := chart.nativeChart.symm.map_source hp
  have he : chart.nativeChart x=p := chart.nativeChart.right_inv hp
  have h := actualStockAffineChart_phase_mem_stabilizer_iff_walls ψ μ H χ ρ Ψ κ B R hR
    hMark hPhase γ hγ chart x hx (Pi.mulSingle i a)
  rw [he] at h
  rw [h]
  constructor
  · intro hfix
    by_contra hi
    exact ha (by simpa using hfix i hi)
  · intro hi j hj
    have hne : j≠i := fun e↦hj (e.symm ▸ hi)
    exact Pi.mulSingle_eq_of_ne (M:=fun _ : I↦Circle) hne a

#print axioms actualStockAffineChart_wall_iff_zeroSlice
#print axioms actualStockAffineChart_phase_mem_stabilizer_iff_walls
#print axioms actualStockAffineChart_target_full_stabilizer_iff_walls
#print axioms actualStockAffineChart_primitivePhase_fixes_iff_wall
end CannasHarness.Chapter28ActualAffineMomentWallsStabilizer
