import CannasHarness.Chapter30ActualNativeAnchoredStockProduct
import Mathlib.Topology.FiberBundle.Trivialization

/-! Put the actual native product on the true saturated open into
stock Bundle.Trivialization for the original projection. Global
totalizations are irrelevant off the partial domains, and use no
nonempty hypothesis or alternative total-space topology. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree.BookActualNativeAnchoredPhasePatch
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

variable {ι G E F H V M : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M] [ContinuousConstSMul G M]
  [TopologicalSpace G] [ChartedSpace V G]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable {P : BookActualMomentBandHomeo μ hInv c r}
  {a : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv (c+a.val))]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv (c+a.val))]
  [ChartedSpace (H × BookActualClockCoordinates ι)
    (BookBandOrbitQuotient G (BookActualPhysicalBandCarrier μ hInv c r))]
local notation "Y" => (BookActualClockCoordinates ι)
local notation "C" => (bookActualClockOpens (BookActualClockCoordinates ι) r)
local notation "La" => (BookPhysicalMomentFibre μ hInv (c+a.val))
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "IE" => 𝓘(ℝ,E)
local notation "IH" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IQ" => 𝓘(ℝ,H×Y)
local notation "IHC" => (ModelWithCorners.prod IH IY)
local notation "IPH" => (ModelWithCorners.prod (ModelWithCorners.prod IV IH) IY)
local notation "IP" => (ModelWithCorners.prod IQ IV)
variable {B : BookActualFixedNativePrincipalAtlas (E:=F) (H:=H) (V:=V)
    (X:=BookPhysicalMomentFibre μ hInv (c+a.val)) G}
  {hμ : Continuous μ} {x : BookPhysicalMomentFibre μ hInv (c+a.val)}
  (J : BookActualNativeAnchoredPhasePatch (E:=E) P a B hμ x)
local notation "S" => (B.sectionAt x)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ)
local notation "W" => (bookActualAnchoredPhasePhysicalOpen P a S hμ)
local notation "O" => (bookActualAnchoredPhaseBase P a S)
local notation "pW" => (bookActualAnchoredPhaseProjection P a S hμ)

/-- The stock forward totalization always puts the actual
orbit class first. Its phase is used only on the real source. -/
def stockForward (u : U) : Q_U×G := by
  classical
  exact (p_U u,if huh : u∈W then (J.stockCoordinates ⟨u,huh⟩).2 else 1)

/-- The required stock inverse is the exact native product on
the true target. Off that target use a representative of the
actual input class, so no nonempty-total-space premise is needed. -/
def stockInverse (v : Q_U×G) : U := by
  classical
  have hp : Function.Surjective (p_U : U → Q_U) := book_band_orbit_class_surjective G
  exact if hq : v.1∈O then (J.stockCoordinates.symm (⟨v.1,hq⟩,v.2)).val
    else Classical.choose (hp v.1)

theorem stock_forward_on (u : W) :
    J.stockForward u.val = ((J.stockCoordinates u).1.val,(J.stockCoordinates u).2) := by
  classical
  unfold stockForward
  rw [dif_pos u.property]
  exact Prod.ext (congrArg Subtype.val (J.stock_coordinates_projects_exact u)).symm rfl

theorem stock_inverse_on (q : O) (g : G) :
    J.stockInverse (q.val,g) = (J.stockCoordinates.symm (q,g)).val := by
  classical
  unfold stockInverse
  rw [dif_pos q.property]

/-- These actual stock maps are C∞ on their precise old source
and target. The proof uses the open subtypes' existing atlases. -/
theorem stock_functions_smooth :
    ContMDiffOn IE IP ∞ J.stockForward (W : Set U) ∧
      ContMDiffOn IP IE ∞ J.stockInverse ((O : Set Q_U) ×ˢ (univ : Set G)) := by
  constructor
  · have he : (fun u : W => J.stockForward u.val) =
        (fun u : W => ((J.stockCoordinates u).1.val,(J.stockCoordinates u).2)) :=
      funext J.stock_forward_on
    have hs : ContMDiff IE IP ∞ (fun u : W => J.stockForward u.val) := by
      rw [he]
      have hA : ContMDiff IP IQ ∞ (fun u : O×G => u.1.val) :=
        contMDiff_subtype_val.comp contMDiff_fst
      exact (hA.prodMk contMDiff_snd).comp J.stockCoordinates.contMDiff
    intro u hu
    have ha : ContMDiffAt IE IP ∞ J.stockForward u :=
      contMDiffAt_subtype_iff.mp (hs (⟨u,hu⟩ : W))
    exact ha.contMDiffWithinAt
  · let T : Opens (Q_U×G) := ⟨(O : Set Q_U) ×ˢ (univ : Set G),(O).isOpen.prod isOpen_univ⟩
    let f (v : T) : O×G := (⟨v.val.1,v.property.1⟩,v.val.2)
    let fb (v : T) : O := (f v).1
    have hfb : ContMDiff IP IQ ∞ fb :=
      (ContMDiff.subtypeVal_comp_iff O fb).mp (contMDiff_fst.comp contMDiff_subtype_val)
    have hfg : ContMDiff IP IV ∞ (fun v : T => v.val.2) :=
      contMDiff_snd.comp contMDiff_subtype_val
    have hf : ContMDiff IP IP ∞ f := hfb.prodMk hfg
    have he : (fun v : T => J.stockInverse v.val) =
        (fun v : T => (J.stockCoordinates.symm (f v)).val) :=
      funext (fun v => J.stock_inverse_on (f v).1 (f v).2)
    have hs : ContMDiff IP IE ∞ (fun v : T => J.stockInverse v.val) := by
      rw [he]
      exact contMDiff_subtype_val.comp (J.stockCoordinates.symm.contMDiff.comp hf)
    intro v hv
    have ha : ContMDiffAt IP IE ∞ J.stockInverse v :=
      contMDiffAt_subtype_iff.mp (hs (⟨v,hv⟩ : T))
    exact ha.contMDiffWithinAt

/-- An actual stock trivialization of the same original band
projection, with the genuine original quotient open as its
base and the literal inverse image as its source. -/
def stockTrivialization : Bundle.Trivialization G (fun u : U => p_U u) where
  toOpenPartialHomeomorph := {
    toPartialEquiv := {
      toFun := J.stockForward
      invFun := J.stockInverse
      source := (W : Set U)
      target := (O : Set Q_U) ×ˢ (univ : Set G)
      map_source' := fun _ h => ⟨h,Set.mem_univ _⟩
      map_target' := by
        intro v hv
        let q : O := ⟨v.1,hv.1⟩
        change J.stockInverse (q.val,v.2) ∈ W
        rw [J.stock_inverse_on q v.2]
        exact (J.stockCoordinates.symm (q,v.2)).property
      left_inv' := by
        intro u hu
        let z : W := ⟨u,hu⟩
        let q := J.stockCoordinates z
        exact (congrArg J.stockInverse (J.stock_forward_on z)).trans
          ((J.stock_inverse_on q.1 q.2).trans
            (congrArg (fun u' : W => u'.val) (J.stockCoordinates.symm_apply_apply z)))
      right_inv' := by
        intro v hv
        let q : O := ⟨v.1,hv.1⟩
        let z := J.stockCoordinates.symm (q,v.2)
        exact (congrArg J.stockForward (J.stock_inverse_on q v.2)).trans
          ((J.stock_forward_on z).trans
            ((congrArg (fun w : O×G => (w.1.val,w.2))
              (J.stockCoordinates.apply_symm_apply (q,v.2))).trans (Prod.eta v))) }
    open_source := (W).isOpen
    open_target := (O).isOpen.prod isOpen_univ
    continuousOn_toFun := J.stock_functions_smooth.1.continuousOn
    continuousOn_invFun := J.stock_functions_smooth.2.continuousOn }
  baseSet := (O : Set Q_U)
  open_baseSet := (O).isOpen
  source_eq := rfl
  target_eq := rfl
  proj_toFun := fun _ _ => rfl

theorem stock_trivialization_domains :
    (J.stockTrivialization).source = (W : Set U) ∧
      (J.stockTrivialization).baseSet = (O : Set Q_U) ∧
      (J.stockTrivialization).target = (O : Set Q_U) ×ˢ (univ : Set G) :=
  ⟨rfl,rfl,rfl⟩

theorem stock_trivialization_native :
    ContMDiffOn IE IP ∞ (J.stockTrivialization) (J.stockTrivialization).source ∧
      ContMDiffOn IP IE ∞ (J.stockTrivialization).toOpenPartialHomeomorph.symm (J.stockTrivialization).target :=
  J.stock_functions_smooth

theorem stock_trivialization_value (u : W) :
    (J.stockTrivialization) u.val = (p_U u.val,(J.physical.symm u).1.1) := by
  change J.stockForward u.val = _
  exact (J.stock_forward_on u).trans
    (Prod.ext (congrArg Subtype.val (J.stock_coordinates_projects_exact u)) rfl)

theorem stock_trivialization_inverse (q : O) (g : G) :
    (J.stockTrivialization).toOpenPartialHomeomorph.symm (q.val,g) =
      (J.stockCoordinates.symm (q,g)).val := J.stock_inverse_on q g

theorem stock_trivialization_inverse_actual_moment (q : O) (g : G) :
    μ ((J.stockTrivialization).toOpenPartialHomeomorph.symm (q.val,g)).val =
      c+(J.orbit q).2.val :=
  (congrArg (fun u : U => μ u.val) (J.stock_trivialization_inverse q g)).trans
    (J.stock_coordinates_inverse_moment q g)

/-- The stock chart is for the original left action, not a
right-action or a new action after bundling. -/
theorem stock_trivialization_original_left (g : G) (u : W) :
    let gu : U := @SMul.smul G U₀ (inferInstance : SMul G U₀) g u.val
    gu ∈ (J.stockTrivialization).source ∧
      (J.stockTrivialization) gu = (p_U u.val,g*((J.stockTrivialization) u.val).2) := by
  let gu : U := @SMul.smul G U₀ (inferInstance : SMul G U₀) g u.val
  obtain ⟨hu,he⟩ := J.stock_coordinates_left g u
  let v : W := ⟨gu,hu⟩
  have hs := J.stock_forward_on v
  have h := congrArg (fun w : O×G => (w.1.val,w.2)) he
  have hp := congrArg Subtype.val (J.stock_coordinates_projects_exact u)
  have hg := congrArg (fun p : Q_U×G => p.2) (J.stock_forward_on u)
  exact ⟨hu,hs.trans (h.trans (Prod.ext hp (congrArg (g * ·) hg.symm)))⟩

end Cannas.ActualBookNearbyFree.BookActualNativeAnchoredPhasePatch
