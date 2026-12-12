import CannasHarness.Chapter26ActualHW20UnitaryAffineMoment

/-! Actual overlap transitions of the original homogeneous ratio charts.
The open domains, inverse, true complex and real derivatives and the
cotangent chain rule are derived from the same nonzero representative. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Function Set Complex ContinuousLinearMap
open scoped Topology ContDiff
namespace CannasHarness.Smooth.Ch26HW20Hopf

variable {n : ℕ}
local notation "N" => Fin (n+1)
local notation "A" => EuclideanSpace ℂ (Fin n)
local notation "E" => EuclideanSpace ℂ N

theorem bookDehomog_nonzero_complex_scale (i : N) (z : E) (c : ℂ)
    (hi : z i ≠ 0) (hc : c ≠ 0) :
    bookDehomog i (c • z) = bookDehomog i z := by
  apply PiLp.ext
  intro j
  rw [bookDehomog_apply,bookDehomog_apply]
  change (c * z (i.succAbove j)) / (c * z i) = _
  field_simp [hi,hc]

/-- The true overlap inside the i-th affine chart, not an arbitrary
chosen set. The j-th homogeneous coordinate of its canonical lift
must be nonzero. -/
def bookPivotTransitionDomain (i j : N) : Set A := {w | bookChartRep i w j ≠ 0}

def bookPivotTransition (i j : N) (w : A) : A := bookDehomog j (bookChartRep i w)

theorem bookChartRep_contDiff_real (i : N) :
    ContDiff ℝ ∞ (bookChartRep i) :=
  contDiff_const.add ((bookChartInsert i).restrictScalars ℝ).contDiff

theorem bookPivotTransition_isOpen (i j : N) :
    IsOpen (bookPivotTransitionDomain i j) := by
  change IsOpen ((fun w : A => bookChartRep i w j) ⁻¹' ({0}ᶜ : Set ℂ))
  exact ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp
    (bookChartRep_contDiff_real i).continuous).isOpen_preimage _ isOpen_compl_singleton

theorem bookChartRep_pivotNormalization_apply (i j : N) (z : E) (hi : z i ≠ 0) :
    bookChartRep i (bookDehomog i z) j = (z i)⁻¹ * z j := by
  rw [bookChartRep_normalization i z hi]
  rfl

theorem bookPivotTransition_mem_on_ray (i j : N) (z : E) (hi : z i ≠ 0) :
    bookDehomog i z ∈ bookPivotTransitionDomain i j ↔ z j ≠ 0 := by
  change bookChartRep i (bookDehomog i z) j ≠ 0 ↔ _
  rw [bookChartRep_pivotNormalization_apply i j z hi]
  exact ⟨fun h hz => h (by rw [hz,mul_zero]),mul_ne_zero (inv_ne_zero hi)⟩

theorem bookPivotTransition_on_ray (i j : N) (z : E) (hi : z i ≠ 0) (hj : z j ≠ 0) :
    bookPivotTransition i j (bookDehomog i z) = bookDehomog j z := by
  rw [bookPivotTransition,bookChartRep_normalization i z hi,bookPivotNormalize,
    bookDehomog_nonzero_complex_scale j z _ hj (inv_ne_zero hi)]

theorem bookPivotTransition_maps (i j : N) :
    MapsTo (bookPivotTransition i j) (bookPivotTransitionDomain i j) (bookPivotTransitionDomain j i) := by
  intro w h
  exact (bookPivotTransition_mem_on_ray j i (bookChartRep i w) h).mpr (bookChartRep_pivot_ne i w)

theorem bookPivotTransition_inverse (i j : N) (w : A) (h : w ∈ bookPivotTransitionDomain i j) :
    bookPivotTransition j i (bookPivotTransition i j w) = w :=
  (bookPivotTransition_on_ray j i (bookChartRep i w) h (bookChartRep_pivot_ne i w)).trans
    (bookDehomog_chartRep i w)

theorem bookPivotTransition_cocycle (i j k : N) (w : A)
    (hj : w ∈ bookPivotTransitionDomain i j) (hk : w ∈ bookPivotTransitionDomain i k) :
    bookPivotTransition j k (bookPivotTransition i j w) = bookPivotTransition i k w :=
  bookPivotTransition_on_ray j k (bookChartRep i w) hj hk

theorem bookPivotTransition_contDiffAt_real (i j : N) (w : A)
    (hw : w ∈ bookPivotTransitionDomain i j) :
    ContDiffAt ℝ ∞ (bookPivotTransition i j) w := by
  let z := bookChartRep i w
  let p : E →L[ℝ] ℂ := (EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ
  have h₀ : p z ≠ 0 := hw
  have hnorm : ContDiffAt ℝ ∞ (bookPivotNormalize j) z :=
    (p.contDiff.contDiffAt.inv h₀).smul contDiffAt_id
  have hq : ContDiffAt ℝ ∞ (bookDehomog j) z :=
    ((bookPivotDrop j).restrictScalars ℝ).contDiff.contDiffAt.comp z hnorm
  exact hq.comp w (bookChartRep_contDiff_real i).contDiffAt

theorem bookPivotTransition_hasFDerivAt_complex (i j : N) (w : A)
    (hw : w ∈ bookPivotTransitionDomain i j) :
    HasFDerivAt (bookPivotTransition i j)
      (((bookPivotDrop j).comp (bookPivotNormalizeD j (bookChartRep i w))).comp
         (bookChartInsert i)) w :=
  (bookDehomog_hasFDerivAt j (bookChartRep i w) hw).comp w
    ((bookChartInsert i).hasFDerivAt.const_add _)

theorem fderiv_bookPivotTransition_real (i j : N) (w u : A)
    (hw : w ∈ bookPivotTransitionDomain i j) :
    fderiv ℝ (bookPivotTransition i j) w u =
      fderiv ℝ (bookDehomog j) (bookChartRep i w) (bookChartInsert i u) := by
  rw [((bookPivotTransition_hasFDerivAt_complex i j w hw).restrictScalars ℝ).fderiv,
    fderiv_bookDehomog_real j (bookChartRep i w) hw]
  rfl

/-- The real, actual open partial homeomorphism of this affine overlap,
with its native partial inverse on the opposite overlap. -/
def bookPivotTransitionOpen (i j : N) : OpenPartialHomeomorph A A where
  toPartialEquiv := {
    toFun := bookPivotTransition i j
    invFun := bookPivotTransition j i
    source := bookPivotTransitionDomain i j
    target := bookPivotTransitionDomain j i
    map_source' := bookPivotTransition_maps i j
    map_target' := bookPivotTransition_maps j i
    left_inv' := fun w h => bookPivotTransition_inverse i j w h
    right_inv' := fun w h => bookPivotTransition_inverse j i w h }
  open_source := bookPivotTransition_isOpen i j
  open_target := bookPivotTransition_isOpen j i
  continuousOn_toFun := fun w h => (bookPivotTransition_contDiffAt_real i j w h).continuousAt.continuousWithinAt
  continuousOn_invFun := fun w h => (bookPivotTransition_contDiffAt_real j i w h).continuousAt.continuousWithinAt

/-- Actual scalar/covector comparison by the real chart transition jet.
The equality premise will be discharged for the literal moment functions. -/
theorem bookPivotTransition_fderiv_glue {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i j : N) (w : A) (hw : w ∈ bookPivotTransitionDomain i j) (F G : A → V)
    (hg : DifferentiableAt ℝ G (bookPivotTransition i j w))
    (agree : ∀ u ∈ bookPivotTransitionDomain i j, F u = G (bookPivotTransition i j u)) :
    fderiv ℝ F w = (fderiv ℝ G (bookPivotTransition i j w)).comp
      (fderiv ℝ (bookPivotTransition i j) w) := by
  have ht : DifferentiableAt ℝ (bookPivotTransition i j) w :=
    ((bookPivotTransition_hasFDerivAt_complex i j w hw).restrictScalars ℝ).differentiableAt
  have he : F =ᶠ[𝓝 w] G ∘ bookPivotTransition i j := by
    filter_upwards [(bookPivotTransition_isOpen i j).mem_nhds hw] with u hu
    exact agree u hu
  exact ((hg.hasFDerivAt.comp w ht.hasFDerivAt).congr_of_eventuallyEq he).fderiv

theorem bookPivotTransition_jet_on_ray (i j : N) (z u : E) (hi : z i ≠ 0) (hj : z j ≠ 0) :
    fderiv ℝ (bookPivotTransition i j) (bookDehomog i z) (fderiv ℝ (bookDehomog i) z u) =
      fderiv ℝ (bookDehomog j) z u := by
  have hdq (k : N) (hk : z k ≠ 0) : DifferentiableAt ℝ (bookDehomog k) z :=
    ((bookDehomog_hasFDerivAt k z hk).restrictScalars ℝ).differentiableAt
  have hmem := (bookPivotTransition_mem_on_ray i j z hi).mpr hj
  have ht : DifferentiableAt ℝ (bookPivotTransition i j) (bookDehomog i z) :=
    ((bookPivotTransition_hasFDerivAt_complex i j _ hmem).restrictScalars ℝ).differentiableAt
  have h := ht.hasFDerivAt.comp z (hdq i hi).hasFDerivAt
  have he (k : N) (hk : z k ≠ 0) : ∀ᶠ q in 𝓝 z, q k ≠ 0 :=
    (EuclideanSpace.proj (𝕜 := ℂ) k).continuous.continuousAt.eventually
      (isOpen_compl_singleton.mem_nhds hk)
  have hEq : bookDehomog j =ᶠ[𝓝 z] bookPivotTransition i j ∘ bookDehomog i := by
    filter_upwards [he i hi,he j hj] with q hqi hqj
    exact (bookPivotTransition_on_ray i j q hqi hqj).symm
  have hJ := (h.congr_of_eventuallyEq hEq).fderiv
  exact (congrArg (fun L : E →L[ℝ] A => L u) hJ).symm

#print axioms bookPivotTransition_on_ray
#print axioms bookPivotTransition_inverse
#print axioms bookPivotTransition_cocycle
#print axioms bookPivotTransition_hasFDerivAt_complex
#print axioms bookPivotTransitionOpen
#print axioms bookPivotTransition_fderiv_glue
#print axioms bookPivotTransition_jet_on_ray
end CannasHarness.Smooth.Ch26HW20Hopf
