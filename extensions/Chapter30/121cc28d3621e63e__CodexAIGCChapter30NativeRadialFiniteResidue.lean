import CannasHarness.CodexAIGCChapter30NativeRadialModelBridge

/-! The actual compact real surface integral is the signed finite
weight sum in supplied normalized disjoint linear-model charts whose
genuine primitive matches the specified model connection. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3400000

noncomputable section
open scoped ContDiff Manifold Topology BigOperators
open Set Filter TopologicalSpace MeasureTheory Module
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.CompactEuclideanStokes
open CannasHarness.Smooth.NativeOrientedIntegration

namespace CannasHarness.Smooth.NativeCutoffStokes

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Fintype ι]
  [ChartedSpace (Coordinates 1) M] [IsManifold 𝓘(ℝ,Coordinates 1) ∞ M]

/-- If the genuine moving primitive is represented in the specified
positive charts by the matching weighted connection primitives, the
actual compact integral equals the numerical signed-residue sum.
The global smooth cutoff and all correction splitting are proved, not
provided as additional local annulus hypotheses. -/
theorem nativeFlatRadial_compactIntegral_formula
    (ho : PositiveAtlas (Pi.basisFun ℝ (Fin 2)) M)
    (U : Opens M) (p : ι → M) (V : ι → Opens M)
    (hU : (U : Set M)ᶜ = range p) (hp : ∀ i, p i ∈ V i)
    (hV : ∀ i, (V i : Set M) ⊆ (chartAt (Coordinates 1) (p i)).source)
    (h0 : ∀ i, nativePlaneChartCoord (p i) (p i) = 0)
    (hD : Pairwise fun i j => Disjoint (V i : Set M) (V j : Set M))
    (α : Form (Coordinates 1) M 2) (hα : α.IsSmooth)
    (β : Form (Coordinates 1) U 1) (hβ : β.IsSmooth)
    (hd : β.exteriorDerivative = Form.pullback (E := Coordinates 1) (Subtype.val : U → M) α)
    (w : ι → ℤ) (hw : ∀ i, w i ≠ 0)
    (θ : ∀ i, NativeCircleConnection (nativeWeightAction (w i)).movingAction)
    (m : ι → ℂ → ℝ) (hm : ∀ i, Continuous (m i))
    (hmodel : ∀ i (y : Coordinates 1), y ∈ (chartAt (Coordinates 1) (p i)).target →
      (chartAt (Coordinates 1) (p i)).symm y ∈ V i →
      Form.inChart (nativeOpenFormExtend U β) (p i) y = nativeCartesianChartPrimitive (θ i) (m i) y) :
    compactTopIntegral volume (Pi.basisFun ℝ (Fin 2)) α =
      ∑ i, (2*Real.pi)*m i 0/(w i : ℝ) := by
  classical
  obtain ⟨P⟩ := nativeFlatRadialPacking_exists U p V hU hp hV h0 hD
  let b := Pi.basisFun ℝ (Fin 2)
  let F (ε : ℝ) := compactTopIntegral volume b (weightForm (P.χ ε) α)
  let G (ε : ℝ) := -(∑ i, nativeWeightedAnnulusKernel (w i) (m i) nativeFlatAnnulusProfile ε)
  have hF : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (compactTopIntegral volume b α)) := by
    have hS : ((U : Set M)ᶜ).Finite := hU.symm ▸ (finite_range p)
    exact nativeFiniteCutoff_compactTopIntegral_tendsto U hS P.χ P.smooth P.bounds P.eventually_one α hα
  have hEq : F =ᶠ[𝓝[>] (0:ℝ)] G := by
    filter_upwards [P.locally_radial] with ε hP
    rcases hP with ⟨he,hsmall,hcut,hoff⟩
    let C := nativeCutoffCorrection U (P.χ ε) β
    have hC : C.IsSmooth :=
      nativeCutoffCorrection_isSmooth U _ (P.smooth ε) (P.support ε) β hβ α hα hd
    have hclosed : IsClosed (⋃ i, P.K i) :=
      isClosed_iUnion_of_finite (fun i => (P.compact i).isClosed)
    have hC0 : ∀ x ∉ ⋃ i, P.K i, C x = 0 := by
      intro x hx
      apply nativeCutoffCorrection_zero_of_eventually_constant U (P.smooth ε) β
      filter_upwards [hclosed.isOpen_compl.mem_nhds hx] with y hy
      exact hoff y hy
    obtain ⟨B,hB,hBz,hBV,_,hI⟩ :=
      compactTopIntegral_disjointChartSplit volume b ho C hC p V P.K
        (fun i => (P.compact i).isClosed) P.subordinate hV hD hC0
    have hterm (i : ι) :
        topFormChartIntegral volume b (B i) (p i) (chartAt (Coordinates 1) (p i)).target =
          nativeWeightedAnnulusKernel (w i) (m i) nativeFlatAnnulusProfile ε := by
      let e := chartAt (Coordinates 1) (p i)
      have hbox : nativeStandardAnnulus ε ⊆ e.target := by
        intro y hy
        have hy' : ‖nativePlaneCoordComplex y‖ ∈ Ioo ε (2*ε) := hy
        exact (P.coord_image i y (hy'.2.le.trans (hsmall i))).1
      have hAll (y : Coordinates 1) (hy : y ∈ e.target) :
          Form.inChart (B i) (p i) y = nativeCartesianChartModel
            (nativePlaneRadialCorrection (w i) (θ i) (m i)
              (fun r => nativeFlatAnnulusProfile (r/ε))) y := by
        by_cases hx : e.symm y ∈ P.K i
        · have hVx : e.symm y ∈ V i := P.subordinate i hx
          have hEB : Form.inChart (B i) (p i) y = Form.inChart C (p i) y := by
            unfold Form.inChart Form.pullback
            change (B i (e.symm y)).compContinuousLinearMap _ = (C (e.symm y)).compContinuousLinearMap _
            rw [hBV i _ hVx]
          rw [hEB]
          exact nativeFlatRadialCorrection_inChart_match he U β (P.χ ε) (P.smooth ε) (p i)
            (V i) hy hVx (hcut i) (w i) (θ i) (m i) (hmodel i y hy hVx)
        · have hy' : y ∉ nativeStandardAnnulus ε := by
            intro h
            have hmem : ‖nativePlaneCoordComplex y‖ ∈ Ioo ε (2*ε) := h
            exact hx (P.coord_image i y (hmem.2.le.trans (hsmall i))).2
          exact (inChart_eq_zero (B i) (p i) (hBz i _ hx)).trans
            (nativeCartesianChartModel_scaled_off he (w i) (hw i) (θ i) (m i)
              nativeFlatAnnulusProfile nativeFlatAnnulusProfile_smooth nativeFlatAnnulusProfile_deriv_off
              y hy').symm
      have hbc := compactTopIntegral_eq_singleChart volume b ho (B i) (hB i) (p i)
        (P.compact i) ((P.subordinate i).trans (hV i)) (hBz i)
      exact hbc.symm.trans (nativeCompact_singleChart_flatWeightedAnnulus he
        (w i) (hw i) (θ i) (m i) (hm i) ho (p i) (B i) (hB i)
        (P.compact i) ((P.subordinate i).trans (hV i)) (hBz i) hbox hAll)
    have hStokes := nativeCutoff_stokesIntegral ho U (P.χ ε) (P.smooth ε) (P.support ε)
      β hβ α hα hd
    change F ε = G ε
    rw [show F ε = -compactTopIntegral volume b C from hStokes, hI]
    simp_rw [hterm]
    rfl
  have hL := (tendsto_finsetSum Finset.univ fun i _ =>
    nativeWeightedAnnulusKernel_tendsto (w i) (m i) (hm i) nativeFlatAnnulusProfile
      (nativeFlatAnnulusProfile_smooth.of_le (by simp))
      (nativeFlatAnnulusProfile_eq_zero le_rfl) (nativeFlatAnnulusProfile_eq_one le_rfl)).neg
  have hG : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 (compactTopIntegral volume b α)) := hF.congr' hEq
  have H := tendsto_nhds_unique hG hL
  simpa only [← Finset.sum_neg_distrib, neg_mul, neg_div, neg_neg] using H

end CannasHarness.Smooth.NativeCutoffStokes
