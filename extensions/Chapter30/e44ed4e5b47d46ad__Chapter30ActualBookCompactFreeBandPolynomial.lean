import CannasHarness.Chapter30ActualCompactReducedVolumePolynomial
import CannasHarness.Chapter30ActualBookDHMeasure

/-! Exact compact free circle-band Duistermaat–Heckman
polynomial in the original period-one clock. This is not
the unrestricted orbifold/multi-torus version. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 45000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology Manifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal BigOperators Polynomial CannasHarness.Smooth.Ch30BookCircle
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

variable {n : ℕ} {G F Z B M : Type*}
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace ℝ G] [IsManifold 𝓘(ℝ,ℝ) ∞ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  [TopologicalSpace B] [ChartedSpace (RealCoordinates (2*n)) B]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*(n+1))) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*(n+1))) ∞ M] [MeasurableSpace M] [BorelSpace M]
local notation "E" => RealCoordinates (2*n)
local notation "V" => RealCoordinates (2*(n+1))
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => 𝓘(ℝ,F×ℝ)
variable {c : ℝ} {O : Opens M}
local notation "J" => nativeMomentInterval c



/-- The exact original DH measure of the compact free model
has one nonnegative polynomial density of degree at most n
on the original period-one band, with the literal quotient
volume used to prove it. An arbitrary nonzero actual circle
marking scale is transported rather than assumed positive. -/
theorem actual_book_period_one_DH_polynomial_on_compact_free_band
    (hc : 0<c)
    (φ : SmoothAction ℝ G F Z) (π : Z→B) (hπ : IsPrincipalBundle (F:=E) φ π)
    (j : ActualBookCircleMarking G)
    (ψ : Diffeomorph IT IV (Z×J) O ∞)
    (μ : M→ℝ) (hμ : ContMDiff IV IR ∞ μ) (hμModel : ∀ q : Z×J, μ (ψ q:M)=(q.2:ℝ))
    (w : SymplecticForm V M) (η : LiouvilleMeasure (n:=n+1) w)
    (omega β : Form E B 2) (hω : omega.IsSmooth) (hβs : β.IsSmooth)
    (α : Form F Z 1) (hα : α.IsSmooth)
    (hβ : (Form.pullback π β : Form F Z 2)=Form.exteriorDerivative α)
    (hNorm : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (hModel : (Form.pullback (fun p : Z×J => (ψ p:M)) w.form : Form (F×ℝ) (Z×J) 2)=
      actualNativeCouplingForm (Form.pullback π omega) α)
    (wred : J→SymplecticForm E B) (hred : ∀ t, (wred t).form=omega-(t:ℝ) • β)
    (ηred : ∀ t : J, LiouvilleMeasure (n:=n) (wred t))
    (hBand : (O:Set M)=μ ⁻¹' Ioo (-c) c) :
    let μbook : M→ℝ := fun p => j.scale*μ p
    let Ibook : Set ℝ := Ioo (-(|j.scale| * c)) (|j.scale| * c)
    ∃ P : ℝ[X], P.natDegree≤n ∧ (∀ s∈Ibook,0≤P.eval s) ∧
      (duistermaatHeckmanMeasure η μbook).restrict Ibook =
        ((volume : Measure ℝ).restrict Ibook).withDensity (fun s => ENNReal.ofReal (P.eval s)) := by
  have hDH := actual_book_period_one_DH_measure_on_compact_free_band hc φ π hπ j ψ μ hμ hμModel
    w η omega β hω hβs α hα hβ hNorm hModel wred hred ηred hBand
  obtain ⟨P,hDeg,hMass⟩ := actual_book_compact_reduced_total_mass_polynomial
    hc omega β hω hβs wred hred ηred
  let k := j.scale
  let Ibook := Ioo (-(|k| * c)) (|k| * c)
  let I := Ioo (-c) c
  let L : ℝ[X] := Polynomial.C k⁻¹ * Polynomial.X
  let Q := P.comp L
  have hk : k≠0 := j.scale_ne_zero
  have hQDeg : Q.natDegree≤n := by
    have hL : L.natDegree≤1 := (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    exact Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul hDeg hL).trans (by simp))
  have hQ (s : ℝ) : Q.eval s=P.eval (s/k) := by
    simp only [Q,L,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    rw [div_eq_mul_inv,mul_comm k⁻¹ s]
  have hIn (s : ℝ) (hs : s∈Ibook) : s/k∈I := by
    have he : k*(s/k)=s := by
      rw [mul_comm,div_mul_cancel₀ _ hk]
    change s/k∈Ioo (-c) c
    rw [←book_clock_preimage_scaled_window k c hk]
    change k*(s/k)∈Ibook
    rwa [he]
  refine ⟨Q,hQDeg,fun s hs => ?_,?_⟩
  · rw [hQ]
    exact (hMass ⟨s/k,hIn s hs⟩).1
  · rw [hDH.2]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet Ibook)] with s hs
    have hsi := hIn s hs
    change actualBookFootprintReducedMass (n:=n) wred ηred univ (s/k)=ENNReal.ofReal (Q.eval s)
    rw [actualBookFootprintReducedMass,dif_pos hsi,hQ]
    exact (hMass ⟨s/k,hsi⟩).2

#print axioms actual_book_period_one_DH_polynomial_on_compact_free_band
end CannasHarness.Smooth.Ch30BookCircle
