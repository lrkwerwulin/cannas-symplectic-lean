import CannasHarness.Chapter28CompactFixedBochnerChart
import CannasHarness.Chapter16LocalTwoFormTransport

/-! Actual ORIGINAL symplectic form transported through the CONSTRUCTED
arbitrary-dimensional compact-group Bochner chart. The coefficient is
literally the native inverse-chart pullback, not a separately supplied
invariant/closed model form. This is not yet symplectic straightening. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBochnerSymplecticModel
open CannasHarness.Smooth
open CannasHarness.Chapter28CompactFixedTangentAverage
open CannasHarness.Chapter28CompactFixedBochnerChart
open CannasHarness.Smooth.Ch16LocalTwoFormTransport
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "MI" => 𝓘(ℝ,E)
local notation "Alt2" => E [⋀^Fin 2]→L[ℝ] ℝ

omit [FiniteDimensional ℝ E] in
private theorem comp_pair (A : Alt2) (L : E →L[ℝ] E) (a b : E) :
    A.compContinuousLinearMap L ![a,b] = A ![L a,L b] := by
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Concrete data DERIVED from the original action and form. The field
coefficient is rigidly the ACTUAL native inverse-chart pullback. -/
structure LocalInvariantSymplecticModel (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
    (p : M) (hp : ∀ g : G, ψ.action g p = p) where
  chart : OpenPartialHomeomorph M E
  center_mem : p ∈ chart.source
  center : chart p = 0
  smooth : ContMDiffOn MI MI ∞ chart chart.source
  inverse_smooth : ContMDiffOn MI MI ∞ chart.symm chart.target
  source_invariant : ∀ g q, ψ.action g q ∈ chart.source ↔ q ∈ chart.source
  equivariant : ∀ g q, q ∈ chart.source →
    chart (ψ.action g q) = fixedTangentRepresentation ψ p hp g (chart q)
  target_invariant : ∀ g y, y ∈ chart.target → fixedTangentRepresentation ψ p hp g y ∈ chart.target
  coefficient_smooth : ContDiffOn ℝ ∞ (show E → Alt2 from Form.pullback chart.symm η.form) chart.target
  coefficient_closed : ∀ y ∈ chart.target, extDeriv (Form.pullback chart.symm η.form) y = 0
  coefficient_invariant : ∀ g y, y ∈ chart.target → ∀ a b : E,
    Form.pullback chart.symm η.form (fixedTangentRepresentation ψ p hp g y)
      ![fixedTangentRepresentation ψ p hp g a,fixedTangentRepresentation ψ p hp g b] =
    Form.pullback chart.symm η.form y ![a,b]
  coefficient_nondegenerate : ∀ y ∈ chart.target, ∀ a : E,
    (∀ b : E, Form.pullback chart.symm η.form y ![a,b] = 0) → a = 0

/-- RAW original symplectic action produces the actual invariant model.
No chart, derivative representation, invariant tensor, local exterior
identity, nondegeneracy transport or inverse is supplied as extra input. -/
theorem exists_actual_invariant_symplectic_model
    (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
    (p : M) (hp : ∀ g : G, ψ.action g p = p) (hη : ψ.IsSymplectic η) :
    Nonempty (LocalInvariantSymplecticModel ψ η p hp) := by
  obtain ⟨e,hep,_hSub,he0,hF,hI,hSat,hEq,_hAvg,_hDer⟩ :=
    exists_original_smooth_equivariant_chart ψ p hp
  let R := fixedTangentRepresentation ψ p hp
  let W : E → Alt2 := Form.pullback e.symm η.form
  have hFAt (q : M) (hq : q ∈ e.source) : ContMDiffAt MI MI ∞ e q :=
    (hF q hq).contMDiffAt (e.open_source.mem_nhds hq)
  have hIAt (y : E) (hy : y ∈ e.target) : ContMDiffAt MI MI ∞ e.symm y :=
    (hI y hy).contMDiffAt (e.open_target.mem_nhds hy)
  have hSD (q : M) (hq : q ∈ e.source) :
      (mfderiv MI MI e.symm (e q)).comp (mfderiv MI MI e q) = ContinuousLinearMap.id ℝ E := by
    have heq : (e.symm ∘ e) =ᶠ[𝓝 q] (id : M → M) :=
      eventuallyEq_of_mem (e.open_source.mem_nhds hq) (fun z hz ↦ e.left_inv hz)
    have hd := heq.mfderiv_eq (I := MI) (I' := MI)
    rw [mfderiv_comp q ((hIAt (e q) (e.map_source hq)).mdifferentiableAt (by simp))
      ((hFAt q hq).mdifferentiableAt (by simp)),mfderiv_id] at hd
    exact hd
  have hDS (y : E) (hy : y ∈ e.target) :
      (mfderiv MI MI e (e.symm y)).comp (mfderiv MI MI e.symm y) = ContinuousLinearMap.id ℝ E := by
    have heq : (e ∘ e.symm) =ᶠ[𝓝 y] (id : E → E) :=
      eventuallyEq_of_mem (e.open_target.mem_nhds hy) (fun z hz ↦ e.right_inv hz)
    have hd := heq.mfderiv_eq (I := MI) (I' := MI)
    rw [mfderiv_comp y ((hFAt (e.symm y) (e.map_target hy)).mdifferentiableAt (by simp))
      ((hIAt y hy).mdifferentiableAt (by simp)),mfderiv_id] at hd
    exact hd
  have hMap (g : G) (y : E) (hy : y ∈ e.target) : R g y ∈ e.target := by
    have hs := (hSat g (e.symm y)).mpr (e.map_target hy)
    have he := hEq g (e.symm y) (e.map_target hy)
    rw [e.right_inv hy] at he
    exact he ▸ e.map_source hs
  have hInvEq (g : G) (y : E) (hy : y ∈ e.target) :
      e.symm (R g y) = ψ.action g (e.symm y) := by
    have hs := (hSat g (e.symm y)).mpr (e.map_target hy)
    have he := hEq g (e.symm y) (e.map_target hy)
    rw [e.right_inv hy] at he
    rw [← he]
    exact e.left_inv hs
  have hAction (g : G) : ContMDiff MI MI ∞ (ψ.action g) :=
    ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hInvDer (g : G) (y : E) (hy : y ∈ e.target) :
      (mfderiv MI MI e.symm (R g y)).comp (R g).toContinuousLinearMap =
      (mfderiv MI MI (ψ.action g) (e.symm y)).comp (mfderiv MI MI e.symm y) := by
    have heq : (e.symm ∘ R g) =ᶠ[𝓝 y] (ψ.action g ∘ e.symm) :=
      eventuallyEq_of_mem (e.open_target.mem_nhds hy) (fun z hz ↦ hInvEq g z hz)
    have hd := heq.mfderiv_eq (I := MI) (I' := MI)
    have hR : ContMDiff MI MI ∞ (R g) := (R g).contDiff.contMDiff
    have hRD : mfderiv MI MI (R g) y = (R g).toContinuousLinearMap := by
      rw [mfderiv_eq_fderiv]
      exact (R g).hasFDerivAt.fderiv
    rw [mfderiv_comp y ((hIAt (R g y) (hMap g y hy)).mdifferentiableAt (by simp))
      (hR.mdifferentiableAt (by simp)),hRD,
      mfderiv_comp y ((hAction g).mdifferentiableAt (by simp))
        ((hIAt y hy).mdifferentiableAt (by simp))] at hd
    exact hd
  have hInv (g : G) (y : E) (hy : y ∈ e.target) (a b : E) :
      W (R g y) ![R g a,R g b] = W y ![a,b] := by
    have ha := DFunLike.congr_fun (hInvDer g y hy) a
    have hb := DFunLike.congr_fun (hInvDer g y hy) b
    have hSymp := congrFun (hη g) (e.symm y)
    have hPair := congrArg (fun A : Alt2 ↦ A ![mfderiv MI MI e.symm y a,mfderiv MI MI e.symm y b]) hSymp
    change ((η.form (e.symm (R g y))).compContinuousLinearMap
      (mfderiv MI MI e.symm (R g y))) ![R g a,R g b] =
      ((η.form (e.symm y)).compContinuousLinearMap (mfderiv MI MI e.symm y)) ![a,b]
    erw [comp_pair (E := E),comp_pair (E := E),hInvEq g y hy,ha,hb]
    change ((η.form (ψ.action g (e.symm y))).compContinuousLinearMap
      (mfderiv MI MI (ψ.action g) (e.symm y)))
        ![mfderiv MI MI e.symm y a,mfderiv MI MI e.symm y b] = _ at hPair
    erw [comp_pair (E := E)] at hPair
    exact hPair
  have hNon (y : E) (hy : y ∈ e.target) (a : E) (hz : ∀ b : E, W y ![a,b] = 0) : a = 0 := by
    let S := mfderiv MI MI e.symm y
    let T := mfderiv MI MI e (e.symm y)
    have hLeft (v : E) : S (T v) = v := by
      have hh := hSD (e.symm y) (e.map_target hy)
      rw [e.right_inv hy] at hh
      exact DFunLike.congr_fun hh v
    have hRight (v : E) : T (S v) = v := DFunLike.congr_fun (hDS y hy) v
    have hSa : S a = 0 := η.isSymplectic.2.2 (e.symm y) (S a) (by
      intro v
      have hh := hz (T v)
      change ((η.form (e.symm y)).compContinuousLinearMap S) ![a,T v] = 0 at hh
      erw [comp_pair (E := E),hLeft v] at hh
      exact hh)
    calc a = T (S a) := (hRight a).symm
         _ = 0 := by rw [hSa,map_zero]
  exact ⟨⟨e,hep,he0,hF,hI,hSat,hEq,hMap,
    pullback_twoForm_smoothOn e.symm e.open_target hI η.form η.isSymplectic.1,
    pullback_closed_onOpen e.symm e.open_target hI η.form η.isSymplectic.1 η.isSymplectic.2.1,
    hInv,hNon⟩⟩

end CannasHarness.Chapter28ActualBochnerSymplecticModel
