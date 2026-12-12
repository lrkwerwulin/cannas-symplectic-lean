import CannasHarness.Chapter30ActualCouplingPhysicalChartDensity
import CannasHarness.Chapter30ActualCouplingChartProductDensity
import CannasHarness.Chapter30ActualLiouvilleWholeChart

/-! The exact physical mass of each actual original chart cell
is the genuine vector polynomial clock marginal, for all Borel
test subsets. Uses the original Liouville measure, not a local
model volume with an unevaluated multiplicative factor. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Metric TopologicalSpace
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling
variable {K I : Type*} [Fintype K] [Fintype I] [DecidableEq I] {n : ℕ}
  {Z M : Type*} [TopologicalSpace Z] [TopologicalSpace M] {c : ℝ}
local notation "EF" => EuclideanSpace ℝ K
local notation "Y" => I→ℝ
local notation "H" => EF×Y
local notation "V" => RealCoordinates (2*n)
local notation "IH" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)
local notation "VB" => actualNativeVectorDomainBall Y c
local notation "N" => Z×VB
variable [ChartedSpace (EuclideanSpace ℝ K) Z] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ K) ∞ Z] [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

theorem actual_book_torus_physical_chart_cell_marginal (e : Fin (2*n)≃K⊕I) (U : Opens M)
    (d : Diffeomorph IH IV N U ∞) (w : SymplecticForm V M) (η : LiouvilleMeasure (n:=n) w)
    (β : Form EF Z 2) (α : I→Form EF Z 1) (hα : ∀ i,(α i).IsSmooth) (hc : 0<c)
    (hΩ : (actualNativeVectorCouplingForm (A:=VB) β α).IsSymplectic)
    (hP : Form.pullback (fun p : N => (d p:M)) w.form=actualNativeVectorCouplingForm (A:=VB) β α)
    (z₀ : Z) (D C : Set EF) (hD : MeasurableSet D) (hDC : D⊆C) (hC : IsCompact C)
    (hCt : C⊆(chartAt EF z₀).target) :
    let t₀ : VB := ⟨0,Metric.mem_ball_self hc⟩
    let g := actualBookAmbientTorusInverseChart e U d z₀ t₀
    let L := bookActualTorusProductEuclideanCoordinates e
    ∃ Q : MvPolynomial I ℝ,Q.totalDegree≤n-Fintype.card I ∧ (∀ t∈ball 0 c,0≤MvPolynomial.eval t Q) ∧
      (∀ T : Set Y,MeasurableSet T →
        η.measure (g '' (L '' (D×ˢ (T∩ball 0 c)))) =
          ∫⁻ t in T∩ball 0 c, ENNReal.ofReal (MvPolynomial.eval t Q) ∂volume) := by
  let t₀ : VB := ⟨0,Metric.mem_ball_self hc⟩
  let g := actualBookAmbientTorusInverseChart e U d z₀ t₀
  let L := bookActualTorusProductEuclideanCoordinates e
  let W : Set Y := ball 0 c
  let Ω : Form H N 2 := actualNativeVectorCouplingForm (A:=VB) β α
  let b := bookNativePhysicalSplitBasis e
  let J := bookNativePhysicalVerticalIndices e
  let a (p : H) := ENNReal.ofReal (Real.sqrt (LinearMap.BilinForm.toMatrix b
    (bookNativeCouplingTensorBilin (E:=H) (Form.inChart Ω (z₀,t₀) p))).det)
  let μ₀ : Measure EF := volume
  let ν₀ : Measure Y := volume
  obtain ⟨Q,hQ,hPos,hMarg⟩ := book_actual_coupling_chart_vector_polynomial_marginal
    β α hα hc z₀ b J (book_native_physical_vertical_basis e) hΩ μ₀ ν₀ D C hD hDC hC hCt
  have hDegree : Q.totalDegree≤n-Fintype.card I := by
    simpa only [J,book_native_physical_vertical_indices_card] using hQ
  refine ⟨Q,hDegree,hPos,?_⟩
  intro T hT
  let C₀ : Set H := D×ˢ (T∩W)
  have hM : MeasurableSet C₀ := hD.prod (hT.inter isOpen_ball.measurableSet)
  have hLm := L.toHomeomorph.measurableEmbedding
  have hI : MeasurableSet (L '' C₀) := hLm.measurableSet_image.mpr hM
  have hGs : L '' C₀⊆g.source := by
    rintro _ ⟨p,hp,rfl⟩
    rw [show g.source=_ from actual_book_ambient_torus_inverse_chart_source e U d z₀ t₀]
    change L.symm (L p)∈(chartAt EF z₀).target×ˢ(VB:Set Y)
    rw [L.symm_apply_apply]
    exact ⟨hCt (hDC hp.1),hp.2.2⟩
  have hMass := actual_book_liouville_whole_chart_measure w η g
    (actual_book_ambient_torus_inverse_chart_smooth e U d z₀ t₀) (L '' C₀) hI hGs
  rw [←(book_actual_torus_product_euclidean_volume e).setLIntegral_comp_emb hLm
    (fun x => ENNReal.ofReal (bookLiouvilleOnActualChart w g x)) C₀] at hMass
  have hA : (∫⁻ p in C₀,ENNReal.ofReal (bookLiouvilleOnActualChart w g (L p)) ∂(μ₀.prod ν₀))=
      ∫⁻ p in C₀,a p ∂(μ₀.prod ν₀) := by
    apply setLIntegral_congr_fun hM
    intro p hp
    exact congrArg ENNReal.ofReal (actual_book_torus_physical_chart_liouville_density e U d w Ω
      hP z₀ t₀ p ⟨hCt (hDC hp.1),hp.2.2⟩)
  have h := congrArg (fun m : Measure Y => m T) hMarg
  change Measure.map (Prod.snd : H→Y) (((μ₀.restrict D).prod (ν₀.restrict W)).withDensity a) T =
    ((ν₀.restrict W).withDensity (fun t => ENNReal.ofReal (MvPolynomial.eval t Q))) T at h
  rw [Measure.map_apply measurable_snd hT,withDensity_apply _ (measurable_snd hT),
    withDensity_apply _ hT,Measure.prod_restrict,Measure.restrict_restrict (measurable_snd hT),
    Measure.restrict_restrict hT] at h
  have hSet : (Prod.snd : H→Y) ⁻¹' T∩(D×ˢ W)=C₀ := by
    ext p
    change (p.2∈T ∧ p.1∈D ∧ p.2∈W) ↔ p.1∈D ∧ p.2∈T ∧ p.2∈W
    exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩
  rw [hSet] at h
  exact hMass.trans (hA.trans h)

#print axioms actual_book_torus_physical_chart_cell_marginal
end CannasHarness.Smooth.Ch30BookCircle
