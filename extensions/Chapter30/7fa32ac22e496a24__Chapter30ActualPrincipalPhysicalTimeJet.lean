import CannasHarness.Chapter30ActualConnectionTopWedgeAlgebra
import CannasHarness.Chapter30ActualNativeOnePeriodStockPrincipalFibers
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! True phase-horizontal tangent map: differentiate the
physical time parametrization of the actual principal section
through each phase point. The actual projection kills the
vertical infinitesimal generator and reads the horizontal part. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

noncomputable section
open Set Filter Topology Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualReferenceTopFrame
open Ch30BookCircle Ch30NativeChern

variable {F E P B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace F P]
  [TopologicalSpace B] [ChartedSpace E B]
local notation "IP" => 𝓘(ℝ,F)
local notation "IB" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,StockCircleModel)
local notation "IS" => (ModelWithCorners.prod (𝓘(ℝ,ℝ)) (𝓘(ℝ,E)))
variable {π : P→B} {act : SmoothAction StockCircleModel Circle F P}

def bookNativePrincipalVertical (act : SmoothAction StockCircleModel Circle F P) (z : P) : F :=
  (show ℝ→L[ℝ]F from mfderiv IR IP (bookNativeStockPeriodOrbit act z) 0) 1

theorem book_native_projection_jet_kills_vertical
    (hπ : ContMDiff IP IB ∞ π) (hInv : ∀ g z,π (act.action g z)=π z) (z : P) :
    (show F→L[ℝ]E from mfderiv IP IB π z) (bookNativePrincipalVertical act z)=0 := by
  let c := bookNativeStockPeriodOrbit act z
  have hc : ContMDiff IR IP ∞ c := book_native_stock_period_orbit_smooth act z
  have hc₀ : c 0=z := book_native_stock_period_orbit_at_zero act z
  have hEq : π∘c=(fun _ : ℝ=>π z) := funext fun t=>book_native_stock_orbit_preserves_base hInv z t
  have h := mfderiv_comp (0:ℝ) (hπ.mdifferentiableAt (by simp) (x:=c 0))
    (hc.mdifferentiableAt (by simp))
  let L : P→(F→L[ℝ]E) := fun s=>by
    change TangentSpace IP s→L[ℝ]TangentSpace IB (π s)
    exact mfderiv IP IB π s
  have hL : L (c 0)=L z := congrArg L hc₀
  change (mfderiv IR IB (π∘c) 0 : ℝ→L[ℝ]E)=
    (L (c 0)).comp (mfderiv IR IP c 0) at h
  rw [hEq,mfderiv_const,hL] at h
  exact (DFunLike.congr_fun h (1:ℝ)).symm

variable (A : BookNativeStockCircleAtlas (E:=E) π act)
include A

def bookNativeTranslatedSection (i : A.cover.Index) (g : Circle) (q : B) : P :=
  act.action g (A.sec i q)

def bookNativePrincipalPhysicalParam (i : A.cover.Index) (g : Circle) (p : ℝ×B) : P :=
  bookNativeStockPeriodOrbit act (bookNativeTranslatedSection A i g p.2) p.1

theorem book_native_translated_section_smoothOn (i : A.cover.Index) (g : Circle) :
    ContMDiffOn IB IP ∞ (bookNativeTranslatedSection A i g) (A.cover.opens i) :=
  act.smooth.comp_contMDiffOn (contMDiffOn_const.prodMk (A.secSmooth i))

theorem book_native_principal_physical_param_smoothOn (i : A.cover.Index) (g : Circle) :
    ContMDiffOn IS IP ∞ (bookNativePrincipalPhysicalParam A i g) (univ×ˢ A.cover.opens i) := by
  have he : ContMDiff IS IC ∞ (actualBookCircleExp∘(Prod.fst : ℝ×B→ℝ)) :=
    actual_book_circle_exp_smooth.comp contMDiff_fst
  have hs : ContMDiffOn IS IP ∞ (bookNativeTranslatedSection A i g ∘ (Prod.snd : ℝ×B→B))
      (univ×ˢ A.cover.opens i) :=
    (book_native_translated_section_smoothOn A i g).comp contMDiff_snd.contMDiffOn (fun _ hx=>hx.2)
  exact act.smooth.comp_contMDiffOn (he.contMDiffOn.prodMk hs)

theorem book_native_principal_physical_param_zero (i : A.cover.Index) (g : Circle) (q : B) :
    bookNativePrincipalPhysicalParam A i g (0,q)=bookNativeTranslatedSection A i g q :=
  book_native_stock_period_orbit_at_zero act _

def bookNativePrincipalPhysicalJet (i : A.cover.Index) (g : Circle) (q : B) : (ℝ×E)→L[ℝ]F :=
  mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,F) (bookNativePrincipalPhysicalParam A i g) (0,q)

theorem book_native_principal_physical_jet_vertical (i : A.cover.Index) (g : Circle)
    (q : B) (hq : q∈A.cover.opens i) :
    bookNativePrincipalPhysicalJet A i g q (1,0)=
      bookNativePrincipalVertical act (bookNativeTranslatedSection A i g q) := by
  let φ := bookNativePrincipalPhysicalParam A i g
  let u : ℝ→ℝ×B := fun t=>(t,q)
  have hOpen : IsOpen (univ×ˢ A.cover.opens i : Set (ℝ×B)) :=
    isOpen_univ.prod (A.cover.open_opens i)
  have hφ : ContMDiffAt IS IP ∞ φ (0,q) :=
    (book_native_principal_physical_param_smoothOn A i g).contMDiffAt
      (hOpen.mem_nhds ⟨mem_univ _,hq⟩)
  have hu : ContMDiff IR IS ∞ u := contMDiff_id.prodMk contMDiff_const
  have h := mfderiv_comp (0:ℝ) (hφ.mdifferentiableAt (by simp))
    (hu.mdifferentiableAt (by simp))
  change (mfderiv IR IP (φ∘u) 0 : ℝ→L[ℝ]F)=
    (bookNativePrincipalPhysicalJet A i g q).comp (mfderiv IR IS u 0) at h
  have hU : (mfderiv IR IS u 0 : ℝ→L[ℝ](ℝ×E))=ContinuousLinearMap.inl ℝ ℝ E :=
    mfderiv_prod_left
  rw [hU] at h
  exact (DFunLike.congr_fun h (1:ℝ)).symm

theorem book_native_principal_physical_jet_horizontal (i : A.cover.Index) (g : Circle)
    (q : B) (hq : q∈A.cover.opens i) (v : E) :
    bookNativePrincipalPhysicalJet A i g q (0,v)=
      (show E→L[ℝ]F from mfderiv IB IP (bookNativeTranslatedSection A i g) q) v := by
  let φ := bookNativePrincipalPhysicalParam A i g
  let u : B→ℝ×B := fun x=>(0,x)
  have hOpen : IsOpen (univ×ˢ A.cover.opens i : Set (ℝ×B)) :=
    isOpen_univ.prod (A.cover.open_opens i)
  have hφ : ContMDiffAt IS IP ∞ φ (0,q) :=
    (book_native_principal_physical_param_smoothOn A i g).contMDiffAt
      (hOpen.mem_nhds ⟨mem_univ _,hq⟩)
  have hu : ContMDiff IB IS ∞ u := contMDiff_const.prodMk contMDiff_id
  have h := mfderiv_comp q (hφ.mdifferentiableAt (by simp)) (hu.mdifferentiableAt (by simp))
  change (mfderiv IB IP (φ∘u) q : E→L[ℝ]F)=
    (bookNativePrincipalPhysicalJet A i g q).comp (mfderiv IB IS u q) at h
  have hU : (mfderiv IB IS u q : E→L[ℝ](ℝ×E))=ContinuousLinearMap.inr ℝ ℝ E :=
    mfderiv_prod_right
  have hEq : φ∘u=bookNativeTranslatedSection A i g :=
    funext fun y=>book_native_principal_physical_param_zero A i g y
  rw [hEq,hU] at h
  exact (DFunLike.congr_fun h v).symm

variable (hInv : ∀ g z,π (act.action g z)=π z)
include hInv in
theorem book_native_projection_comp_physical_jet (i : A.cover.Index) (g : Circle)
    (q : B) (hq : q∈A.cover.opens i) :
    (show F→L[ℝ]E from mfderiv IP IB π (bookNativeTranslatedSection A i g q)).comp
      (bookNativePrincipalPhysicalJet A i g q)=ContinuousLinearMap.snd ℝ ℝ E := by
  let φ := bookNativePrincipalPhysicalParam A i g
  have hOpen : IsOpen (univ×ˢ A.cover.opens i : Set (ℝ×B)) :=
    isOpen_univ.prod (A.cover.open_opens i)
  have hn := hOpen.mem_nhds (show ((0:ℝ),q)∈univ×ˢ A.cover.opens i from ⟨mem_univ _,hq⟩)
  have hφ : ContMDiffAt IS IP ∞ φ (0,q) :=
    (book_native_principal_physical_param_smoothOn A i g).contMDiffAt hn
  have hEq : (π∘φ) =ᶠ[𝓝 ((0:ℝ),q)] (Prod.snd : ℝ×B→B) :=
    Filter.eventuallyEq_of_mem hn (fun y hy=>by
      change π (act.action (actualBookCircleExp y.1) (act.action g (A.sec i y.2)))=y.2
      rw [hInv,hInv,A.secProject i y.2 hy.2])
  let D : P→(F→L[ℝ]E) := fun z=>by
    change TangentSpace IP z→L[ℝ]TangentSpace IB (π z)
    exact mfderiv IP IB π z
  have h := mfderiv_comp ((0:ℝ),q)
    (A.projectionSmooth.mdifferentiableAt (by simp) (x:=φ (0,q))) (hφ.mdifferentiableAt (by simp))
  change (mfderiv IS IB (π∘φ) (0,q) : (ℝ×E)→L[ℝ]E)=
    (D (φ (0,q))).comp (bookNativePrincipalPhysicalJet A i g q) at h
  have hD : D (φ (0,q))=D (bookNativeTranslatedSection A i g q) :=
    congrArg D (book_native_principal_physical_param_zero A i g q)
  rw [hEq.mfderiv_eq (I:=IS) (I':=IB),mfderiv_snd,hD] at h
  exact h.symm

theorem book_native_principal_physical_param_shift (i : A.cover.Index) (g : Circle)
    (t : ℝ) (y : ℝ×B) :
    bookNativePrincipalPhysicalParam A i g (y.1+t,y.2)=
      bookNativePrincipalPhysicalParam A i (actualBookCircleExp t*g) y := by
  change act.action (actualBookCircleExp (y.1+t)) (act.action g (A.sec i y.2))=
    act.action (actualBookCircleExp y.1) (act.action (actualBookCircleExp t*g) (A.sec i y.2))
  rw [actual_book_circle_exp_add,act.mul,act.mul (actualBookCircleExp t) g]

theorem book_native_principal_physical_jet_at_time (i : A.cover.Index) (g : Circle)
    (t : ℝ) (q : B) (hq : q∈A.cover.opens i) :
    (show (ℝ×E)→L[ℝ]F from mfderiv IS IP (bookNativePrincipalPhysicalParam A i g) (t,q))=
      bookNativePrincipalPhysicalJet A i (actualBookCircleExp t*g) q := by
  let φ := bookNativePrincipalPhysicalParam A i g
  let τ : ℝ×B→ℝ×B := Prod.map (fun r=>r+t) id
  have hOpen : IsOpen (univ×ˢ A.cover.opens i : Set (ℝ×B)) :=
    isOpen_univ.prod (A.cover.open_opens i)
  have hτ₀ : τ (0,q)=(t,q) := Prod.ext (zero_add _) rfl
  have hφ : ContMDiffAt IS IP ∞ φ (τ (0,q)) :=
    (book_native_principal_physical_param_smoothOn A i g).contMDiffAt
      (hOpen.mem_nhds ⟨mem_univ _,hq⟩)
  have hR : HasMFDerivAt IR IR (fun r : ℝ=>r+t) 0 (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (0:ℝ)).add_const t).hasMFDerivAt
  have hB : HasMFDerivAt IB IB (id : B→B) q (ContinuousLinearMap.id ℝ E) := hasMFDerivAt_id _
  have hτ := HasMFDerivAt.prodMap (p:=((0:ℝ),q)) hR hB
  have he : φ∘τ=bookNativePrincipalPhysicalParam A i (actualBookCircleExp t*g) :=
    funext fun y=>book_native_principal_physical_param_shift A i g t y
  let D : ℝ×B→((ℝ×E)→L[ℝ]F) := fun y=>by
    change TangentSpace IS y→L[ℝ]TangentSpace IP (φ y)
    exact mfderiv IS IP φ y
  have h := (hφ.mdifferentiableAt (by simp)).hasMFDerivAt.comp ((0:ℝ),q) hτ
  have h' := h.mfderiv
  change (mfderiv IS IP (φ∘τ) (0,q) : (ℝ×E)→L[ℝ]F)=
    (D (τ (0,q))).comp ((show ℝ→L[ℝ]ℝ from mfderiv IR IR (fun r : ℝ=>r+t) 0).prodMap
      (show E→L[ℝ]E from mfderiv IB IB (id : B→B) q)) at h'
  have hR' : (mfderiv IR IR (fun r : ℝ=>r+t) 0 : ℝ→L[ℝ]ℝ)=ContinuousLinearMap.id ℝ ℝ := hR.mfderiv
  have hB' : (mfderiv IB IB (id : B→B) q : E→L[ℝ]E)=ContinuousLinearMap.id ℝ E := hB.mfderiv
  have hProd := congrArg₂ (fun (f : ℝ→L[ℝ]ℝ) (g : E→L[ℝ]E)=>f.prodMap g) hR' hB'
  have hD : D (τ (0,q))=D (t,q) := congrArg D hτ₀
  have hid : (ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ E)=
        ContinuousLinearMap.id ℝ (ℝ×E) := by
    apply ContinuousLinearMap.ext
    intro y
    rfl
  rw [he,hD,hProd,hid,ContinuousLinearMap.comp_id] at h'
  exact h'.symm

#print axioms book_native_projection_jet_kills_vertical
#print axioms book_native_principal_physical_param_smoothOn
#print axioms book_native_principal_physical_param_zero
#print axioms book_native_principal_physical_jet_vertical
#print axioms book_native_principal_physical_jet_horizontal
#print axioms book_native_projection_comp_physical_jet
#print axioms book_native_principal_physical_param_shift
#print axioms book_native_principal_physical_jet_at_time
end CannasHarness.Smooth.Ch30ActualReferenceTopFrame
