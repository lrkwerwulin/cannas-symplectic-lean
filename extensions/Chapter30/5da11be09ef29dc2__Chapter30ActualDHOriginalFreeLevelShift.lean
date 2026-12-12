import CannasHarness.Chapter30ActualOriginalFreeZeroDHDensity
import CannasHarness.Chapter30ActualDHTranslateClock

/-! Invoke the real native free zero level theorem at any
actual supplied free level of the original proper moment map.
The shift of the proper smooth Hamiltonian map and its period
one convention are checked before gluing. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 41000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal Polynomial
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling Ch25BasicDescent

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


/-- At original period-one value a, actual original principal
level data imply the exact centered local law, with no supplied
model, reduced family, density or polynomial. -/
theorem actual_book_DH_centered_polynomial_from_original_free_level
    (ψ : SmoothAction ℝ G V M) (φ : SmoothAction ℝ G F Z) (j : ActualBookCircleMarking G)
    (w : SymplecticForm V M) (hψ : ψ.IsSymplectic w)
    (μ : M→ℝ) (hμ : ContMDiff IV IR ∞ μ) (hProper : IsProperMap μ) (a : ℝ)
    (hμInv : ∀ g p, μ (ψ.action g p)=μ p)
    (i : ClosedSubmanifold F Z V M) (hLevel : range i.inclusion=μ ⁻¹' {a/j.scale})
    (hI : ∀ g z, i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (hHam : ∀ (p : M) (v : V), (show V→L[ℝ] ℝ from mfderiv IV IR μ p) v=
      Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v)
    (π : Z→B) (hπ : IsPrincipalBundle (F:=E) φ π) (w₀ : SymplecticForm E B)
    (hR₀ : IsReducedSymplecticForm (EZ:=F) (EQ:=E) i.inclusion π w w₀)
    (α : Form F Z 1) (hα : α.IsSmooth)
    (hNorm : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (hαInv : ∀ g z (v : F), Form.eval₁ α (φ.action g z)
      ((show F→L[ℝ] F from mfderiv IF IF (φ.action g) z) v)=Form.eval₁ α z v) :
    let η := (actualBookNativeLiouvilleMeasure (m:=n+1) w).measure
    let μbook : M→ℝ := fun p => j.scale*μ p
    ∃ r : ℝ, 0<r ∧ ∃ P : ℝ[X], P.natDegree≤n ∧
      BookDHOnWindow (Measure.map (fun p => μbook p-a) η) (Ioo (-r) r) P := by
  let b := a/j.scale
  let μ₀ : M→ℝ := fun p => μ p-b
  have hμ₀ : ContMDiff IV IR ∞ μ₀ := hμ.sub contMDiff_const
  have hProper₀ : IsProperMap μ₀ := (Homeomorph.subRight b).isProperMap.comp hProper
  have hInv₀ (g : G) (p : M) : μ₀ (ψ.action g p)=μ₀ p :=
    congrArg (fun y : ℝ => y-b) (hμInv g p)
  have hLevel₀ : range i.inclusion=μ₀ ⁻¹' {0} := by
    rw [hLevel]
    ext p
    change μ p=b ↔ μ p-b=0
    exact sub_eq_zero.symm
  have hHam₀ (p : M) (v : V) :
      (show V→L[ℝ] ℝ from mfderiv IV IR μ₀ p) v =
        Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v := by
    let L : V→L[ℝ] ℝ := mfderiv IV IR μ p
    let R : V→L[ℝ] ℝ := mfderiv IV IR μ₀ p
    have hD : HasMFDerivAt IV IR μ p L := (hμ.mdifferentiableAt (by simp)).hasMFDerivAt
    have hC : HasMFDerivAt IV IR (fun _ : M => b) p (0:V→L[ℝ]ℝ) := hasMFDerivAt_const b p
    have h' : R=L-0 := (hD.sub hC).mfderiv
    change R v=_
    rw [h',sub_zero]
    exact hHam p v
  have hClock : (fun p => j.scale*μ₀ p)=(fun p => j.scale*μ p-a) := by
    funext p
    change j.scale*(μ p-b)=j.scale*μ p-a
    rw [mul_sub,show j.scale*b=a from by
      change j.scale*(a/j.scale)=a
      rw [mul_comm,div_mul_cancel₀ _ j.scale_ne_zero]]
  obtain ⟨r,hr,P,hD,hnn,hρ⟩ := actual_book_period_one_DH_local_polynomial_from_free_original_zero
    ψ φ j w hψ μ₀ hμ₀ hProper₀ hInv₀ i hLevel₀ hI hHam₀ π hπ w₀ hR₀ α hα hNorm hαInv
  change (Measure.map (fun p => j.scale*μ₀ p) (actualBookNativeLiouvilleMeasure (m:=n+1) w).measure).restrict
    (Ioo (-r) r) = ((volume:Measure ℝ).restrict (Ioo (-r) r)).withDensity
    (fun s => ENNReal.ofReal (P.eval s)) at hρ
  rw [hClock] at hρ
  exact ⟨r,hr,P,hD,hnn,hρ⟩

/-- On the actual unshifted original moment line, the same
free-level inputs give a polynomial on a nontrivial interval
around a, for the same original Liouville pushforward. -/
theorem actual_book_DH_local_polynomial_at_original_free_level
    (ψ : SmoothAction ℝ G V M) (φ : SmoothAction ℝ G F Z) (j : ActualBookCircleMarking G)
    (w : SymplecticForm V M) (hψ : ψ.IsSymplectic w)
    (μ : M→ℝ) (hμ : ContMDiff IV IR ∞ μ) (hProper : IsProperMap μ) (a : ℝ)
    (hμInv : ∀ g p, μ (ψ.action g p)=μ p)
    (i : ClosedSubmanifold F Z V M) (hLevel : range i.inclusion=μ ⁻¹' {a/j.scale})
    (hI : ∀ g z, i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (hHam : ∀ (p : M) (v : V), (show V→L[ℝ] ℝ from mfderiv IV IR μ p) v=
      Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v)
    (π : Z→B) (hπ : IsPrincipalBundle (F:=E) φ π) (w₀ : SymplecticForm E B)
    (hR₀ : IsReducedSymplecticForm (EZ:=F) (EQ:=E) i.inclusion π w w₀)
    (α : Form F Z 1) (hα : α.IsSmooth)
    (hNorm : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (hαInv : ∀ g z (v : F), Form.eval₁ α (φ.action g z)
      ((show F→L[ℝ] F from mfderiv IF IF (φ.action g) z) v)=Form.eval₁ α z v) :
    let η := (actualBookNativeLiouvilleMeasure (m:=n+1) w).measure
    let μbook : M→ℝ := fun p => j.scale*μ p
    ∃ r : ℝ, 0<r ∧ ∃ P : ℝ[X], P.natDegree≤n ∧
      BookDHOnWindow (Measure.map μbook η) (Ioo (a-r) (a+r)) P := by
  let η := (actualBookNativeLiouvilleMeasure (m:=n+1) w).measure
  let μbook : M→ℝ := fun p => j.scale*μ p
  have hμb : Measurable μbook := measurable_const.mul hμ.continuous.measurable
  obtain ⟨r,hr,P,hD,hP⟩ := actual_book_DH_centered_polynomial_from_original_free_level
    ψ φ j w hψ μ hμ hProper a hμInv i hLevel hI hHam π hπ w₀ hR₀ α hα hNorm hαInv
  have hShift : BookDHOnWindow (Measure.map (fun s => s-a) (Measure.map μbook η)) (Ioo (-r) r) P := by
    rw [Measure.map_map (measurable_sub_const a) hμb]
    exact hP
  exact ⟨r,hr,bookTranslatedPolynomial P a,(book_translated_polynomial_degree P a).trans hD,
    actual_book_DH_untranslate_window _ a r P hShift⟩

#print axioms actual_book_DH_centered_polynomial_from_original_free_level
#print axioms actual_book_DH_local_polynomial_at_original_free_level
end CannasHarness.Smooth.Ch30BookCircle
