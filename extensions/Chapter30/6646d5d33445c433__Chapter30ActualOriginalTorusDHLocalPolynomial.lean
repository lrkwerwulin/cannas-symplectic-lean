import CannasHarness.Chapter30ActualTorusPhysicalBandMarginal
import CannasHarness.Chapter30ActualTranslatedPolynomialDensity
import CannasHarness.Chapter30ActualOriginalBookTorusCouplingEquivalence

/-! Genuine local Duistermaat–Heckman density for an actual
proper Hamiltonian torus on a literal standard Euclidean
ambient model. No quotient or freeness is required, and an
unattained regular value is handled without a dimension premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 11800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Metric TopologicalSpace Module
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle
open CannasHarness.Chapter29StandardCircleProductManifold Ch30ActualCircleCoupling

variable {I M : Type} [Fintype I] [DecidableEq I] {n : ℕ}
local notation "Y" => I→ℝ
local notation "V" => RealCoordinates (2*n)
local notation "IV" => 𝓘(ℝ,V)
local notation "IY" => 𝓘(ℝ,Y)
local notation "BD" => CircleProductModel I
local notation "G" => I→Circle
local notation "TD" => BD→L[ℝ]ℝ
local notation "K0" => Fin (finrank ℝ V-finrank ℝ Y)
local notation "EK" => ActualNativeRegularLevelModel V Y
local notation "IK" => 𝓘(ℝ,EK)
local notation "IH" => 𝓘(ℝ,EK×Y)
variable [TopologicalSpace M] [T2Space M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M] [BorelSpace M]

def BookNativeVectorDHOnWindow (ν : Measure Y) (W : Set Y) (Q : MvPolynomial I ℝ) : Prop :=
  (∀ x∈W,0≤MvPolynomial.eval x Q) ∧
    ν.restrict W=((volume : Measure Y).restrict W).withDensity (fun x => ENNReal.ofReal (MvPolynomial.eval x Q))

omit [Fintype I] [DecidableEq I] [TopologicalSpace M] [T2Space M] [ChartedSpace V M] [IsManifold IV ∞ M] [BorelSpace M] in
private theorem book_original_native_torus_moment_restrict (η : Measure M) (f : M→Y) (hf : Measurable f)
    (W : Set Y) (hW : MeasurableSet W) :
    (Measure.map f η).restrict W=Measure.map f (η.restrict (f ⁻¹' W)) := by
  refine Measure.ext fun S hS => ?_
  rw [Measure.restrict_apply hS,Measure.map_apply hf (hS.inter hW),Measure.map_apply hf hS,
    Measure.restrict_apply (hf hS),preimage_inter]

theorem actual_original_proper_book_torus_DH_local_polynomial :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction BD G V M) (w : SymplecticForm V M) (μ : M→TD),
      IsMomentMap ψ w μ → ψ.IsSymplectic w → IsProperMap μ →
    ∀ η : LiouvilleMeasure (n:=n) w,
      let f : M→Y := actualBookTorusDualCoordinates ∘ μ
      ∀ a∈actualNativeRegularMomentValueSet (E:=V) f,
        ∃ c>0,∃ Q : MvPolynomial I ℝ,Q.totalDegree≤n-Fintype.card I ∧
          BookNativeVectorDHOnWindow (Measure.map f η.measure) (ball a c) Q := by
  classical
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ hSymp hProper η
  dsimp only
  intro a ha
  let f : M→Y := actualBookTorusDualCoordinates ∘ μ
  let hf := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).1
  let Z := ActualNativeRegularLevel f a
  let hZ : ∀ z : Z,Surjective (nativeRegularLevelDerivative (E:=V) f z) := fun z => ha z.1 z.2
  letI := actualNativeRegularLevelChartedSpace f hf a hZ
  letI := actualNativeRegularLevel_isManifold f hf a hZ
  obtain ⟨c,hc,d₀,α,hα,hΩ,hP,hf₁,_,_⟩ :=
    actual_original_proper_book_torus_local_coupling_equivalence ψ w μ hμ hSymp hProper a ha
  let B := actualNativeVectorDomainBall Y c
  let U := actualNativeVectorMomentBand f hf.continuous a c
  have hr := book_original_native_torus_moment_restrict η.measure f hf.continuous.measurable (ball a c)
    isOpen_ball.measurableSet
  have hModel : IH=ModelWithCorners.prod IK IY := modelWithCornersSelf_prod
  let d : Diffeomorph IH IV (Z×B) U ∞ :=
    ⟨d₀.toEquiv,hModel.symm ▸ d₀.contMDiff,hModel.symm ▸ d₀.symm.contMDiff⟩
  by_cases hNZ : Nonempty Z
  · let z : Z := Classical.choice hNZ
    have hl : finrank ℝ Y≤finrank ℝ V :=
      LinearMap.finrank_le_finrank_of_surjective (f:=(nativeRegularLevelDerivative (E:=V) f z.1).toLinearMap)
        (hZ z)
    have hv : finrank ℝ V=2*n := by simp
    have hy : finrank ℝ Y=Fintype.card I := by simp
    let e : Fin (2*n)≃K0⊕I := Fintype.equivOfCardEq (by
      simpa only [Fintype.card_fin,Fintype.card_sum,hv,hy] using
        (Nat.sub_add_cancel (by simpa only [hv,hy] using hl : Fintype.card I≤2*n)).symm)
    have hfP : IsProperMap f := actualBookTorusDualCoordinates.toHomeomorph.isProperMap.comp hProper
    letI : CompactSpace Z := actualNativeRegularLevel_compact_of_originalProper f a hfP
    letI : MeasurableSpace Z := borel Z
    letI : BorelSpace Z := ⟨rfl⟩
    let β : Form EK Z 2 := Form.pullback (E:=EK) (Subtype.val : Z→M) w.form
    let f₀ : M→Y := fun p => f p-a
    have hM : Measurable f₀ := hf.continuous.measurable.sub measurable_const
    have hf₀ (p : Z×B) : f₀ (d p:M)=(p.2:Y) := by
      change f (d₀ p:M)-a=(p.2:Y)
      have H : f (d₀ p:M)=a+(p.2:Y) := hf₁ p
      exact (congrArg (fun t : Y => t-a) H).trans (by abel)
    obtain ⟨Q,hQ,hPos,hMarg⟩ := actual_book_torus_physical_band_polynomial_marginal e U d w η β α
      hα hc hΩ hP f₀ hM hf₀
    let q := bookActualTorusTranslatedMvPolynomial a Q
    have hPos' (x : Y) (hx : x∈ball a c) : 0≤MvPolynomial.eval x q := by
      rw [show MvPolynomial.eval x q=MvPolynomial.eval (x-a) Q from book_actual_torus_translated_polynomial_eval a x Q]
      exact hPos (x-a) (by simpa only [mem_ball,dist_eq_norm,sub_zero] using hx)
    have hD := book_actual_torus_translated_density (η.measure.restrict (U:Set M))
      f hf.continuous.measurable a c Q hMarg
    exact ⟨c,hc,q,(book_actual_torus_translated_polynomial_degree a Q).trans hQ,hPos',hr.trans hD⟩
  · have hu : (U:Set M)=∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr (fun p hp => hNZ ?_)
      exact ⟨(d.symm ⟨p,hp⟩).1⟩
    have hm : (Measure.map f η.measure).restrict (ball a c)=0 := by
      rw [hr,show f ⁻¹' ball a c=(U:Set M) from rfl,hu,Measure.restrict_empty,Measure.map_zero]
    exact ⟨c,hc,0,by simp,by simp,by rw [hm]; simp⟩

#print axioms actual_original_proper_book_torus_DH_local_polynomial
end CannasHarness.Smooth.Ch30BookCircle
