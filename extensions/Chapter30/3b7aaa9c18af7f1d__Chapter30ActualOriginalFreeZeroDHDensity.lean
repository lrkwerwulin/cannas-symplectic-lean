import CannasHarness.Chapter30ActualNativeLiouvilleMeasure
import CannasHarness.Chapter30ActualBookCompactFreeBandPolynomial
import CannasHarness.Chapter30ActualCannasProposition30_7

/-! Feed the actual original 30.6 free-zero data and the
native original quotient into the exact free-circle DH local
polynomial theorem. The model, curvature, neighboring reduced
forms, both original Liouville carriers, and density polynomial
are proved/constructed, not supplied as hypotheses. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 41000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology Manifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal Polynomial
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling Ch25BasicDescent

section ClockDifferential

variable {W X H : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace X] [ChartedSpace W X]
  [Group H] [TopologicalSpace H] [ChartedSpace ℝ H]
local notation "IX" => 𝓘(ℝ,W)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The measured old-to-book change of coordinates is the
actual Hamiltonian moment of the literal period-one orbit
derivative, not simply a change of notation for the parameter. -/
theorem actual_book_period_one_circle_moment_differential
    (ψ : SmoothAction ℝ H W X) (j : ActualBookCircleMarking H)
    (omega : Form W X 2) (μ : X→ℝ) (hμ : ContMDiff IX IR ∞ μ)
    (hHam : ∀ (p : X) (v : W), (show W→L[ℝ] ℝ from mfderiv IX IR μ p) v=
      Form.eval₂ omega p (ψ.fundamental (1:ℝ) p) v)
    (p : X) (v : W) :
    (show W→L[ℝ] ℝ from mfderiv IX IR (fun p' => j.scale*μ p') p) v=
      Form.eval₂ omega p
        ((show ℝ→L[ℝ] W from mfderiv IR IX (fun t : ℝ => ψ.action (j.exp t) p) 0) 1) v := by
  let L : W→L[ℝ] ℝ := mfderiv IX IR μ p
  let K : W→L[ℝ] ℝ := mfderiv IX IR (fun p' => j.scale*μ p') p
  let A : ℝ→L[ℝ] W := mfderiv IR IX (fun t : ℝ => ψ.action (j.exp t) p) 0
  have hBase : HasMFDerivAt IX IR μ p L :=
    (hμ.mdifferentiableAt (by simp)).hasMFDerivAt
  have h : K=j.scale•L := (hBase.const_smul j.scale).mfderiv
  have hA : A 1=j.scale•(show W from ψ.fundamental (1:ℝ) p) :=
    actual_book_marked_circle_fundamental_scale j ψ p
  change K v=Form.eval₂ omega p (A 1) v
  rw [h,hA]
  change j.scale • L v=Form.eval₂ omega p (j.scale•ψ.fundamental (1:ℝ) p) v
  have hLv : L v=Form.eval₂ omega p (ψ.fundamental (1:ℝ) p) v := hHam p v
  rw [hLv]
  let x : W := ψ.fundamental (1:ℝ) p
  have hU (z : W) : Function.update (![x,v] : Fin 2→W) 0 z = ![z,v] := by
    funext a
    fin_cases a <;> rfl
  have hx := (omega p).toAlternatingMap.map_update_smul ![x,v] 0 j.scale x
  rw [hU (j.scale•x),hU x] at hx
  exact hx.symm

end ClockDifferential

variable {n : ℕ} {G : Type} {F Z B M : Type*}
  [CommGroup G] [TopologicalSpace G] [T2Space G] [ChartedSpace ℝ G]
  [LieGroup 𝓘(ℝ,ℝ) ∞ G] [CompactSpace G] [PreconnectedSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  [TopologicalSpace B] [ChartedSpace (RealCoordinates (2*n)) B]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ B] [MeasurableSpace B] [BorelSpace B]
  [TopologicalSpace M] [T2Space M] [LindelofSpace M]
  [ChartedSpace (RealCoordinates (2*(n+1))) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*(n+1))) ∞ M] [MeasurableSpace M] [BorelSpace M]
local notation "E" => RealCoordinates (2*n)
local notation "V" => RealCoordinates (2*(n+1))
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IF" => 𝓘(ℝ,F)

/-- For the genuine original free zero level and its chosen
principal reduction and connection, the actual period-one DH
measure has one polynomial density near zero. Neither ambient
nor reduced Liouville measures, band size, curvature, underlying
symplectic model, nor any density polynomial is given. -/
theorem actual_book_period_one_DH_local_polynomial_from_free_original_zero
    (ψ : SmoothAction ℝ G V M) (φ : SmoothAction ℝ G F Z) (j : ActualBookCircleMarking G)
    (w : SymplecticForm V M) (hψ : ψ.IsSymplectic w)
    (μ : M→ℝ) (hμ : ContMDiff IV IR ∞ μ) (hProper : IsProperMap μ)
    (hμInv : ∀ g p, μ (ψ.action g p)=μ p)
    (i : ClosedSubmanifold F Z V M) (hLevel : range i.inclusion=μ ⁻¹' {0})
    (hI : ∀ g z, i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (hHam : ∀ (p : M) (v : V), (show V→L[ℝ] ℝ from mfderiv IV IR μ p) v=
      Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v)
    (π : Z→B) (hπ : IsPrincipalBundle (F:=E) φ π) (w₀ : SymplecticForm E B)
    (hR₀ : IsReducedSymplecticForm (EZ:=F) (EQ:=E) i.inclusion π w w₀)
    (α : Form F Z 1) (hα : α.IsSmooth)
    (hNorm : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (hαInv : ∀ g z (v : F), Form.eval₁ α (φ.action g z)
      ((show F→L[ℝ] F from mfderiv IF IF (φ.action g) z) v)=Form.eval₁ α z v) :
    ∃ d : ℝ, 0<d ∧ ∃ P : ℝ[X], P.natDegree≤n ∧ (∀ s∈Ioo (-d) d,0≤P.eval s) ∧
      let μbook : M→ℝ := fun p => j.scale*μ p
      (duistermaatHeckmanMeasure (actualBookNativeLiouvilleMeasure (m:=n+1) w) μbook).restrict (Ioo (-d) d) =
        ((volume : Measure ℝ).restrict (Ioo (-d) d)).withDensity (fun s => ENNReal.ofReal (P.eval s)) := by
  letI : CompactSpace Z := actual_circle_embedded_level_compact hProper i 0 hLevel
  letI : CompactSpace B := ⟨by
    have hK := isCompact_range hπ.projection_smooth.continuous
    rw [(actual_principal_projection_surjective hπ).range_eq] at hK
    exact hK⟩
  obtain ⟨β,⟨hβs,hβc,hβ⟩,_⟩ :=
    actual_circle_principal_curvature_exists_unique hπ α hα hNorm hαInv
  obtain ⟨c,hc,d,hσ,hD,hM,hE,hZ⟩ :=
    actual_cannas_lemma_30_6 ψ φ w hψ μ hμ hProper hμInv i hLevel hI hπ.free hHam α hα hNorm hαInv
  let J := nativeMomentInterval c
  change (actualNativeCouplingForm (δ:=c) (Form.pullback i.inclusion w.form) α).IsSymplectic at hσ
  change (Form.pullback (fun p : Z×J => (d p:M)) w.form : Form (F×ℝ) (Z×J) 2)=
    actualNativeCouplingForm (Form.pullback i.inclusion w.form) α at hD
  have hR : (Form.pullback i.inclusion w.form : Form F Z 2)=Form.pullback π w₀.form := hR₀
  rw [hR] at hσ hD
  let wred : J→SymplecticForm E B := fun t => ⟨w₀.form-(t:ℝ)•β,
    actual_circle_affine_reduced_symplectic hπ w₀ α β hα hNorm hβs hβc hβ hσ t⟩
  have hRed (t : J) : (wred t).form=w₀.form-(t:ℝ)•β := rfl
  let ηred : ∀ t : J, LiouvilleMeasure (n:=n) (wred t) :=
    fun t => actualBookNativeLiouvilleMeasure (wred t)
  let η := actualBookNativeLiouvilleMeasure (m:=n+1) w
  have hBand : (nativeMomentBand μ hμ.continuous c:Set M)=μ ⁻¹' Ioo (-c) c := rfl
  have hOut := actual_book_period_one_DH_polynomial_on_compact_free_band hc
    φ π hπ j d μ hμ hM w η w₀.form β w₀.isSymplectic.1 hβs α hα hβ hNorm hD
    wred hRed ηred hBand
  change ∃ P : ℝ[X], P.natDegree≤n ∧ (∀ s∈Ioo (-(|j.scale| * c)) (|j.scale| * c),0≤P.eval s) ∧ _ at hOut
  exact ⟨|j.scale| * c, mul_pos (abs_pos.mpr j.scale_ne_zero) hc, hOut⟩

#print axioms actual_book_period_one_circle_moment_differential
#print axioms actual_book_period_one_DH_local_polynomial_from_free_original_zero
end CannasHarness.Smooth.Ch30BookCircle
