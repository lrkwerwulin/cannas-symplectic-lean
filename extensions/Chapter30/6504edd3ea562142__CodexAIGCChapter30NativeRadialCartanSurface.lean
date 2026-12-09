import CannasHarness.CodexAIGCChapter30NativeRadialFiniteResidue

/-! Real Cartan surface application: use the proved canonical moving
primitive rather than providing any independently chosen primitive. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3300000

noncomputable section
open scoped ContDiff Manifold Topology BigOperators
open Set Filter TopologicalSpace MeasureTheory Module
open ContinuousAlternatingMap ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.CompactEuclideanStokes
open CannasHarness.Smooth.NativeOrientedIntegration

namespace CannasHarness.Smooth.NativeCutoffStokes

section Weight
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

theorem nativeWedgeOne_functionForm (θ : Form E M 1) (m : M → ℝ) :
    nativeWedgeOne θ (nativeFunctionForm m) = weightForm m θ := by
  funext p
  let A : NativeAlt E 1 := θ p
  let B : NativeAlt E 0 := constOfIsEmpty ℝ E (Fin 0) (m p)
  change wedgeCovector (nativeOneCovector A) B = m p • A
  apply ContinuousAlternatingMap.ext
  intro v
  rw [wedgeCovector_apply, Fin.sum_univ_one, nativeOneCovector_apply]
  have hv : (![v 0] : Fin 1 → E) = v := by
    funext j
    fin_cases j
    rfl
  rw [hv]
  change (-1:ℝ)^(0:ℕ) * (A v * m p) = m p * A v
  ring

theorem nativeOpenFormExtend_weightForm {k : ℕ} (U : Opens M) (m : M → ℝ)
    (B : Form E U k) :
    nativeOpenFormExtend U (weightForm (m ∘ (Subtype.val : U → M)) B) =
      weightForm m (nativeOpenFormExtend U B) := by
  funext x
  by_cases hx : x ∈ U
  · let q : U := ⟨x,hx⟩
    have hx1 := nativeOpenFormExtend_apply U (weightForm (m ∘ (Subtype.val : U → M)) B) q
    have hx2 := nativeOpenFormExtend_apply U B q
    change nativeOpenFormExtend U (weightForm (m ∘ (Subtype.val : U → M)) B) x = _ at hx1
    change nativeOpenFormExtend U B x = _ at hx2
    rw [hx1]
    change m x • B q = m x • nativeOpenFormExtend U B x
    rw [hx2]
    rfl
  · rw [nativeOpenFormExtend_off U _ hx]
    change 0 = m x • nativeOpenFormExtend U B x
    rw [nativeOpenFormExtend_off U B hx,smul_zero]

end Weight

/-- The actual normalized model connection, extended by zero then
expressed in the same positive real coordinate system as the integral. -/
def nativeCartesianChartConnection {w : ℤ}
    (θ : NativeCircleConnection (nativeWeightAction w).movingAction)
    (y : Coordinates 1) : NativeAlt (Coordinates 1) 1 :=
  (show NativeAlt ℂ 1 from nativeOpenFormExtend (nativeWeightAction w).movingLocus
    θ.oneForm (nativePlaneCoordComplex y)).compContinuousLinearMap
    nativePlaneCoordComplex.toContinuousLinearMap

theorem nativeCartesianChartPrimitive_eq_smul {w : ℤ}
    (θ : NativeCircleConnection (nativeWeightAction w).movingAction)
    (μ : ℂ → ℝ) (y : Coordinates 1) :
    nativeCartesianChartPrimitive θ μ y =
      (-μ (nativePlaneCoordComplex y)) • nativeCartesianChartConnection θ y := by
  let U := (nativeWeightAction w).movingLocus
  let L := nativePlaneCoordComplex
  have he : nativeWeightFirstPrimitive w θ μ =
      weightForm ((fun z => -μ z) ∘ (Subtype.val : U → ℂ)) θ.oneForm := by
    unfold nativeWeightFirstPrimitive
    change -nativeWedgeOne θ.oneForm (nativeFunctionForm (μ ∘ (Subtype.val : U → ℂ))) = _
    rw [nativeWedgeOne_functionForm]
    funext q
    change -(μ q.val • θ.oneForm q) = (-μ q.val) • θ.oneForm q
    exact (neg_smul _ _).symm
  unfold nativeCartesianChartPrimitive nativeCartesianChartConnection
  rw [he, nativeOpenFormExtend_weightForm]
  let B : NativeAlt ℂ 1 := nativeOpenFormExtend U θ.oneForm (L y)
  change ((-μ (L y)) • B).compContinuousLinearMap L.toContinuousLinearMap =
    (-μ (L y)) • B.compContinuousLinearMap L.toContinuousLinearMap
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Fintype ι]
  [ChartedSpace (Coordinates 1) M] [IsManifold 𝓘(ℝ,Coordinates 1) ∞ M]

/-- Source-faithful real surface form of the fixed-point sum, with the
canonical moving Cartan primitive constructed from the actual invariant
metric. What remains supplied is the genuine normalized weighted
connection comparison in the specified charts; constructing such
equivariant linear charts is a separate problem. -/
theorem nativeBookCartan_surface_radialResidue
    (a : NativeCircleAction (Coordinates 1) M)
    (g : NativeInvariantRiemannianMetric a)
    (A : NativeEvenInvariantForms a) (hA : NativeEvenCartanEquations a 1 A)
    (μ : M → ℝ) (hμ : (A 0).val = nativeFunctionForm μ)
    (ho : PositiveAtlas (Pi.basisFun ℝ (Fin 2)) M)
    (p : ι → M) (V : ι → Opens M)
    (hfixed : a.fixedLocus = range p) (hp : ∀ i, p i ∈ V i)
    (hV : ∀ i, (V i : Set M) ⊆ (chartAt (Coordinates 1) (p i)).source)
    (h0 : ∀ i, nativePlaneChartCoord (p i) (p i) = 0)
    (hD : Pairwise fun i j => Disjoint (V i : Set M) (V j : Set M))
    (w : ι → ℤ) (hw : ∀ i, w i ≠ 0)
    (θ : ∀ i, NativeCircleConnection (nativeWeightAction (w i)).movingAction)
    (m : ι → ℂ → ℝ) (hm : ∀ i, Continuous (m i))
    (hscalar : ∀ i (y : Coordinates 1), y ∈ (chartAt (Coordinates 1) (p i)).target →
      (chartAt (Coordinates 1) (p i)).symm y ∈ V i →
      μ ((chartAt (Coordinates 1) (p i)).symm y) = m i (nativePlaneCoordComplex y))
    (hconnection : ∀ i (y : Coordinates 1), y ∈ (chartAt (Coordinates 1) (p i)).target →
      (chartAt (Coordinates 1) (p i)).symm y ∈ V i →
      Form.inChart (nativeOpenFormExtend a.movingLocus g.movingConnection.oneForm) (p i) y =
        nativeCartesianChartConnection (θ i) y) :
    compactTopIntegral volume (Pi.basisFun ℝ (Fin 2)) (A 1).val =
      ∑ i, (2*Real.pi)*μ (p i)/(w i : ℝ) := by
  let B : NativeEvenInvariantForms a.movingAction := fun k => a.movingRestrict (A k)
  let β := nativeLocalizationCandidate g.movingConnection B 0
  have hdim : Module.finrank ℝ (Coordinates 1) = 2*(0+1) := by simp [Coordinates]
  have hdiff := nativeLocalization_top_exact g.movingConnection 0 hdim
    a.movingAction_generator_ne_zero B (a.movingRestrict_evenCartanEquations 1 A hA)
  have hd : β.val.exteriorDerivative =
      Form.pullback (E := Coordinates 1) (Subtype.val : a.movingLocus → M) (A 1).val :=
    congrArg Subtype.val hdiff
  let f : a.movingLocus → M := Subtype.val
  have hB : (B 0).val = nativeFunctionForm (μ ∘ f) := by
    funext x
    change Form.pullback (E := Coordinates 1) f (A 0).val x = _
    rw [nativeOpenPullback_eval,hμ]
    rfl
  have hβ : β.val = weightForm ((fun x => -μ x) ∘ f) g.movingConnection.oneForm := by
    change -nativeWedgeOne g.movingConnection.oneForm (B 0).val = _
    rw [hB,nativeWedgeOne_functionForm]
    funext x
    change -(μ x.val • g.movingConnection.oneForm x) = (-μ x.val) • g.movingConnection.oneForm x
    exact (neg_smul _ _).symm
  have hBmodel (i : ι) (y : Coordinates 1) (hy : y ∈ (chartAt (Coordinates 1) (p i)).target)
      (hv : (chartAt (Coordinates 1) (p i)).symm y ∈ V i) :
      Form.inChart (nativeOpenFormExtend a.movingLocus β.val) (p i) y =
        nativeCartesianChartPrimitive (θ i) (m i) y := by
    rw [hβ, nativeOpenFormExtend_weightForm, weightForm_inChart,
      hconnection i y hy hv, nativeCartesianChartPrimitive_eq_smul]
    exact congrArg (fun t : ℝ => (-t) • nativeCartesianChartConnection (θ i) y) (hscalar i y hy hv)
  have hU : (a.movingLocus : Set M)ᶜ = range p := by
    change a.fixedLocusᶜᶜ = range p
    rwa [compl_compl]
  rw [nativeFlatRadial_compactIntegral_formula ho a.movingLocus p V hU hp hV h0 hD
    (A 1).val (A 1).property.1 β.val β.property.1 hd w hw θ m hm hBmodel]
  apply Finset.sum_congr rfl
  intro i _
  let e := chartAt (Coordinates 1) (p i)
  have hsrc : p i ∈ e.source := mem_chart_source (Coordinates 1) (p i)
  have h := hscalar i (e (p i)) (e.map_source hsrc) (by rw [e.left_inv hsrc]; exact hp i)
  change μ (e.symm (e (p i))) = m i (nativePlaneChartCoord (p i) (p i)) at h
  rw [e.left_inv hsrc,h0 i] at h
  rw [← h]

end CannasHarness.Smooth.NativeCutoffStokes
