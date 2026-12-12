import CannasHarness.Chapter30ActualDHRegularChamberImage
import CannasHarness.Chapter29StandardCircleProductManifold

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1950000
noncomputable section
open Set Function Topology MeasureTheory
open scoped ContDiff ENNReal Manifold
open CannasHarness CannasHarness.Smooth
open CannasHarness.Smooth.Ch30RegularPositivity
open CannasHarness.Chapter29StandardCircleProductManifold
namespace ActualStrictRegularDHAudit

theorem raw_projection_with_nontrivial_kernel (p : ℝ×ℝ) :
    ∃ (A : Set ℝ) (W : Set (ℝ×ℝ)), IsOpen A ∧ p.1∈A ∧ IsOpen W ∧ p∈W ∧
      A⊆Prod.fst '' W ∧ ∃ c : ℝ≥0∞,0<c ∧ c<⊤ ∧
        ∀ N : Set ℝ, MeasurableSet N → N⊆A →
          c*(volume : Measure ℝ) N ≤ ((volume : Measure ℝ).prod (volume : Measure ℝ)) (W∩Prod.fst ⁻¹' N) := by
  let P : (ℝ×ℝ)→L[ℝ]ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hD : Surjective (fderiv ℝ (@Prod.fst ℝ ℝ) p) := by
    change Surjective (fderiv ℝ (P : (ℝ×ℝ)→ℝ) p)
    rw [P.fderiv]
    exact fun y => ⟨(y,0),rfl⟩
  obtain ⟨A,W,hA,hpA,hW,hpW,_,hSub,c,hc,hcf,hL⟩ :=
    actual_submersion_haar_uniform_lower (@Prod.fst ℝ ℝ) univ isOpen_univ p (mem_univ p)
      P.contDiff.contDiffOn hD ((volume : Measure ℝ).prod (volume : Measure ℝ)) (volume : Measure ℝ)
  exact ⟨A,W,hA,hpA,hW,hpW,hSub,c,hc,hcf,hL⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (RealCoordinates 6) M]
  [IsManifold 𝓘(ℝ,RealCoordinates 6) ∞ M] [MeasurableSpace M] [BorelSpace M]
local notation "ES" => RealCoordinates 6

theorem raw_actual_original_chart_density_lower (w : SymplecticForm ES M) (η : LiouvilleMeasure (n:=3) w)
    (m : M→ℝ) (hm : ContMDiff 𝓘(ℝ,ES) 𝓘(ℝ,ℝ) ∞ m) (p : M)
    (hp : Surjective (mfderiv 𝓘(ℝ,ES) 𝓘(ℝ,ℝ) m p : ES→L[ℝ]ℝ)) :
    ∃ V : Set ℝ, IsOpen V ∧ m p∈V ∧ (∀ x∈V, ∃ q : M,m q=x) ∧
      ∃ c : ℝ≥0∞,0<c ∧ c<⊤ ∧
        ∀ A : Set ℝ,MeasurableSet A → A⊆V →
          c*(volume : Measure ℝ) A≤(Measure.map m η.measure) A := by
  exact actual_original_liouville_regular_source_uniform_lower (n := 3) w η m hm p hp (volume : Measure ℝ)

theorem raw_actual_pointwise_strict_positive (w : SymplecticForm ES M) (η : LiouvilleMeasure (n:=3) w)
    (m : M→ℝ) (hm : ContMDiff 𝓘(ℝ,ES) 𝓘(ℝ,ℝ) ∞ m) (p : M)
    (hp : Surjective (mfderiv 𝓘(ℝ,ES) 𝓘(ℝ,ℝ) m p : ES→L[ℝ]ℝ))
    (V : Set ℝ) (hV : IsOpen V) (hx : m p∈V) (r : ℝ→ℝ) (hr : ContinuousOn r V)
    (hLaw : (Measure.map m η.measure).restrict V=
      ((volume : Measure ℝ).restrict V).withDensity (fun y => ENNReal.ofReal (r y))) :
    0<r (m p) :=
  actual_original_DH_continuous_density_pos_at_regular_source
    (n := 3) w η m hm p hp (volume : Measure ℝ) V hV hx r hr hLaw

local notation "BD" => CircleProductModel (Fin 2)
local notation "CD" => (BD→L[ℝ]ℝ)
local notation "T" => (Fin 2→Circle)
local notation "Y" => (Fin 2→ℝ)
local instance : ChartedSpace BD T := standardCircleProductChartedSpace (Fin 2)
local instance : IsManifold 𝓘(ℝ,BD) ∞ T := standardCircleProductIsManifold (Fin 2)

variable (ψ : SmoothAction BD T ES M) (w : SymplecticForm ES M) (η : LiouvilleMeasure (n:=3) w)
  (μ : M→CD) (hμ : IsMomentMap ψ w μ) (hProper : IsProperMap μ)
  (e : CD ≃L[ℝ] Y) (U : Set Y) (hU : IsOpen U) (hConn : IsPreconnected U)
  (hReg : ∀ p : M,e (μ p)∈U →
    Surjective (mfderiv 𝓘(ℝ,ES) 𝓘(ℝ,Y) (fun q => e (μ q)) p : ES→L[ℝ]Y))
  (P : MvPolynomial (Fin 2) ℝ) (hP : ∀ y∈U,0≤MvPolynomial.eval y P)
  (hLaw : (Measure.map (fun p => e (μ p)) η.measure).restrict U=
     ((volume : Measure Y).restrict U).withDensity (fun y => ENNReal.ofReal (MvPolynomial.eval y P)))

include ψ w η hμ hProper hU hConn hReg hP hLaw

/-- A single genuinely attained regular value forces literal
strict positivity on the entire actual rank-two regular chamber. -/
theorem raw_rank_two_attained_chamber
    (a : Y) (ha : a∈U) (p : M) (hp : e (μ p)=a) :
    (∀ y∈U,∃ q : M,e (μ q)=y) ∧ ∀ y∈U,0<MvPolynomial.eval y P := by
  obtain ⟨_,h⟩ := actual_original_moment_DH_regular_chamber_strict_sign_dichotomy (n := 3)
    ψ w η μ hμ hProper e U hU hConn hReg P hP hLaw
  obtain h | h := h
  · exact h
  · exact False.elim (Set.disjoint_left.mp h.1 ha ⟨p,hp⟩)

/-- A single empty regular level forces the actual representative
to vanish throughout the same connected regular chamber. -/
theorem raw_rank_two_empty_chamber
    (a : Y) (ha : a∈U) (hp : ∀ p : M,e (μ p)≠a) :
    (∀ y∈U,∀ p : M,e (μ p)≠y) ∧ ∀ y∈U,MvPolynomial.eval y P=0 := by
  obtain ⟨_,h⟩ := actual_original_moment_DH_regular_chamber_strict_sign_dichotomy (n := 3)
    ψ w η μ hμ hProper e U hU hConn hReg P hP hLaw
  obtain h | h := h
  · obtain ⟨p,hpa⟩ := h.1 ha
    exact False.elim (hp p hpa)
  · exact ⟨fun y hy p hpy => Set.disjoint_left.mp h.1 hy ⟨p,hpy⟩,h.2⟩

#print axioms raw_projection_with_nontrivial_kernel
#print axioms raw_actual_original_chart_density_lower
#print axioms raw_actual_pointwise_strict_positive
#print axioms raw_rank_two_attained_chamber
#print axioms raw_rank_two_empty_chamber
end ActualStrictRegularDHAudit
