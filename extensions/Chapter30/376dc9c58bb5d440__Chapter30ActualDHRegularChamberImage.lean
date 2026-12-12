import CannasHarness.Chapter30ActualDHRegularDensityPositive
import Mathlib.Algebra.MvPolynomial.Degrees

/-! In a connected open chamber of genuine regular values of a
proper moment map, every level is attained or none is. Where the
original connected-window polynomial law applies, its literal
nonnegative representative is strictly positive (respectively
identically zero), with no freeness/effectivity assumption. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal Manifold
namespace CannasHarness.Smooth.Ch30RegularPositivity
open Ch30DirectRegularSource

section RegularImage
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M] [BorelSpace M]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)
local notation "IF" => 𝓘(ℝ,F)

theorem actual_original_preconnected_regular_chamber_all_or_none_attained
    (w : SymplecticForm ES M) (η : LiouvilleMeasure w)
    (f : M→F) (hf : ContMDiff IE IF ∞ f) (hProper : IsProperMap f)
    (ν : Measure F) [ν.IsAddHaarMeasure]
    (U : Set F) (hConn : IsPreconnected U)
    (hReg : f ⁻¹' U ⊆ actualNativeRegularSource (E := ES) f) :
    U⊆range f ∨ Disjoint U (range f) := by
  have hInt : ∀ y∈U, y∈range f → y∈interior (range f) := by
    rintro _ hy ⟨p,rfl⟩
    obtain ⟨A,hA,ha,hsub,_⟩ := actual_original_liouville_regular_source_uniform_lower
      w η f hf p (hReg hy) ν
    exact interior_maximal hsub hA ha
  by_cases hSub : U⊆range f
  · exact Or.inl hSub
  · refine Or.inr (Set.disjoint_left.mpr ?_)
    intro y hy hyR
    obtain ⟨z,hz,hzR⟩ := not_subset.mp hSub
    have hCover : U⊆interior (range f) ∪ (range f)ᶜ := by
      intro a ha
      by_cases haR : a∈range f
      · exact Or.inl (hInt a ha haR)
      · exact Or.inr haR
    obtain ⟨q,_,hqI,hqC⟩ :=
      hConn (interior (range f)) (range f)ᶜ isOpen_interior
        hProper.isClosed_range.isOpen_compl hCover ⟨y,hy,hInt y hy hyR⟩ ⟨z,hz,hzR⟩
    exact hqC (interior_subset hqI)

theorem actual_original_regular_window_continuous_density_sign
    (w : SymplecticForm ES M) (η : LiouvilleMeasure w)
    (f : M→F) (hf : ContMDiff IE IF ∞ f) (hProper : IsProperMap f)
    (ν : Measure F) [ν.IsAddHaarMeasure]
    (U : Set F) (hU : IsOpen U)
    (hReg : f ⁻¹' U ⊆ actualNativeRegularSource (E := ES) f)
    (r : F→ℝ) (hr : ContinuousOn r U) (hn : ∀ y∈U,0≤r y)
    (hLaw : (duistermaatHeckmanMeasure η f).restrict U=
      (ν.restrict U).withDensity (fun y => ENNReal.ofReal (r y))) :
    ∀ y∈U, (0<r y ↔ y∈range f) ∧ (r y=0 ↔ y∉range f) := by
  intro y hy
  by_cases h : y∈range f
  · have hPos : 0<r y := by
      obtain ⟨p,rfl⟩ := h
      exact actual_original_DH_continuous_density_pos_at_regular_source
        w η f hf p (hReg hy) ν U hU hy r hr hLaw
    simp [h,hPos,hPos.ne']
  · have hz := actual_original_DH_continuous_density_zero_at_empty_value
      w η f hProper ν U hU y hy h r hr (hn y hy) hLaw
    simp [h,hz]

end RegularImage

section ActualMoment
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
variable {n : ℕ} {M : Type*} {I : Type} [Fintype I]
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M] [BorelSpace M]
local notation "ES" => RealCoordinates (2*n)
local notation "Y" => (I→ℝ)

omit [Fintype I] in
private theorem continuous_eval_poly (P : MvPolynomial I ℝ) :
    Continuous (fun x : Y => MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using (continuous_const : Continuous (fun _ : Y => a))
  | add p q hp hq =>
    have H : (fun x : Y => MvPolynomial.eval x (p+q)) =
        ((fun x : Y => MvPolynomial.eval x p) + fun x : Y => MvPolynomial.eval x q) := by
      funext x
      exact map_add (MvPolynomial.eval x) p q
    exact H.symm ▸ hp.add hq
  | mul_X p i hp =>
    have H : (fun x : Y => MvPolynomial.eval x (p*MvPolynomial.X i)) =
        ((fun x : Y => MvPolynomial.eval x p) * fun x : Y => x i) := by
      funext x
      change MvPolynomial.eval x (p*MvPolynomial.X i)=MvPolynomial.eval x p*x i
      rw [map_mul,MvPolynomial.eval_X]
    exact H.symm ▸ hp.mul (continuous_apply i)

/-- Exact literal pushforward of the actual original proper moment map
in the supplied dual coordinates. The previously validated local/chamber
polynomial identity is the input, not a hypothesis of positive density
or full/empty image. No finite-kernel or regular reduction hypothesis. -/
theorem actual_original_moment_DH_regular_chamber_strict_sign_dichotomy
    (ψ : SmoothAction D G ES M) (w : SymplecticForm ES M) (η : LiouvilleMeasure w)
    (μ : M→D→L[ℝ]ℝ) (hμ : IsMomentMap ψ w μ) (hProper : IsProperMap μ)
    (e : (D→L[ℝ]ℝ) ≃L[ℝ] Y)
    (U : Set Y) (hU : IsOpen U) (hConn : IsPreconnected U)
    (hReg : (e ∘ μ) ⁻¹' U ⊆ actualNativeRegularSource (E := ES) (e ∘ μ))
    (P : MvPolynomial I ℝ)
    (hPos : ∀ y∈U, 0≤MvPolynomial.eval y P)
    (hLaw : (duistermaatHeckmanMeasure η (e ∘ μ)).restrict U=
      ((volume : Measure Y).restrict U).withDensity (fun y => ENNReal.ofReal (MvPolynomial.eval y P))) :
    (∀ y∈U, (0<MvPolynomial.eval y P ↔ y∈range (e ∘ μ)) ∧
      (MvPolynomial.eval y P=0 ↔ y∉range (e ∘ μ))) ∧
    ((U⊆range (e ∘ μ) ∧ ∀ y∈U,0<MvPolynomial.eval y P) ∨
      (Disjoint U (range (e ∘ μ)) ∧ ∀ y∈U,MvPolynomial.eval y P=0)) := by
  have hf : ContMDiff 𝓘(ℝ,ES) 𝓘(ℝ,Y) ∞ (e ∘ μ) :=
    e.contDiff.contMDiff.comp hμ.smooth
  have hF := e.toHomeomorph.isProperMap.comp hProper
  have hsign := actual_original_regular_window_continuous_density_sign w η (e ∘ μ) hf hF
    (volume : Measure Y) U hU hReg (fun y => MvPolynomial.eval y P)
    (continuous_eval_poly P).continuousOn hPos hLaw
  refine ⟨hsign,?_⟩
  obtain h | h := actual_original_preconnected_regular_chamber_all_or_none_attained
    w η (e ∘ μ) hf hF (volume : Measure Y) U hConn hReg
  · exact Or.inl ⟨h,fun y hy => (hsign y hy).1.mpr (h hy)⟩
  · exact Or.inr ⟨h,fun y hy => (hsign y hy).2.mpr (Set.disjoint_left.mp h hy)⟩

end ActualMoment
#print axioms actual_original_preconnected_regular_chamber_all_or_none_attained
#print axioms actual_original_regular_window_continuous_density_sign
#print axioms actual_original_moment_DH_regular_chamber_strict_sign_dichotomy
end CannasHarness.Smooth.Ch30RegularPositivity
