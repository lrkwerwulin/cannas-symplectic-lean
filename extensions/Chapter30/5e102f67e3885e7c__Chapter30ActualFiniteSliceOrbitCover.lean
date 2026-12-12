import CannasHarness.Chapter30ActualFiniteSliceOrbitFibres
import CannasHarness.Chapter30ActualFiniteDiagonalSliceCover

/-! The actual finite cover of an invariant open neighborhood in
the ORIGINAL action space. It is the literal orbit product, not
a separately provided quotient manifold or covering. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
noncomputable section
open Set Function Topology
namespace CannasHarness.Smooth.Ch30FiniteCoverVolume

section Definitions
variable {G X M : Type*} [Group G] [MulAction G M]

def actualSliceOrbitImage (s : X→M) (W : Set X) : Set M :=
  actualSliceOrbitProduct (G := G) s '' (univ×ˢW)

def actualSliceOrbitProjection (s : X→M) (W : Set X) :
    G×W → actualSliceOrbitImage (G := G) s W :=
  fun p => ⟨actualSliceOrbitProduct (G := G) s (p.1,p.2.val),
    ⟨(p.1,p.2.val),⟨mem_univ _,p.2.2⟩,rfl⟩⟩

theorem actualSliceOrbitProjection_surjective (s : X→M) (W : Set X) :
    Surjective (actualSliceOrbitProjection (G := G) s W) := by
  rintro ⟨m,⟨⟨g,x⟩,hx,rfl⟩⟩
  exact ⟨(g,⟨x,hx.2⟩),rfl⟩

theorem actualSliceOrbitImage_invariant (s : X→M) (W : Set X)
    (g : G) (m : M) (hm : m∈actualSliceOrbitImage (G := G) s W) :
    g•m∈actualSliceOrbitImage (G := G) s W := by
  rcases hm with ⟨⟨a,x⟩,hx,rfl⟩
  exact ⟨(g*a,x),hx,mul_smul _ _ _⟩

variable (H : Subgroup G) [MulAction H X]
variable (W : Set X) (hInv : ∀ (a : H) (x : X),a•x∈W ↔ x∈W)

/-- Actual inherited action on the invariant slice window. -/
@[reducible]
def actualRestrictedSliceAction : MulAction H W where
  smul a x := ⟨a•x.val,(hInv a x.val).mpr x.2⟩
  one_smul x := Subtype.ext (one_smul H x.val)
  mul_smul a b x := Subtype.ext (mul_smul a b x.val)

@[reducible]
def actualFiniteSliceDeckAction : MulAction H (G×W) :=
  @actualDiagonalSliceAction G W _ H (actualRestrictedSliceAction H W hInv)

variable [TopologicalSpace X] [ContinuousConstSMul H X]

theorem actualRestrictedSliceAction_continuous :
    letI aW := actualRestrictedSliceAction H W hInv
    letI : SMul H W := aW.toSMul
    ContinuousConstSMul H W := by
  letI aW := actualRestrictedSliceAction H W hInv
  letI : SMul H W := aW.toSMul
  refine ⟨fun a => ?_⟩
  exact ((continuous_const_smul a).comp continuous_subtype_val).subtype_mk _
end Definitions

section OrbitCover
variable {G X M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [TopologicalSpace M] [T2Space M] [MulAction G M] [ContinuousSMul G M]
variable (H : Subgroup G) [Finite H] [MulAction H X] [ContinuousConstSMul H X]

/-- Starting with a true local equivariant slice germ at the original
orbit, construct an invariant original open neighborhood and its
actual finite quotient covering by the literal product phase map. -/
theorem exists_actual_finite_slice_original_orbit_cover
    (s : X→M) (hs : Continuous s) (z : X)
    (hStab : H=MulAction.stabilizer G (s z))
    (hFix : ∀ a : H,a•z=z)
    (hEquiv : ∀ (a : H) (x : X),s (a•x)=a.val • s x)
    (C : OpenPartialHomeomorph (G×X) M)
    (hCenter : ((1:G),z)∈C.source)
    (hC : EqOn (actualSliceOrbitProduct (G := G) s) C C.source) :
    ∃ (W : Set X) (hInv : ∀ (a : H) (x : X),a•x∈W ↔ x∈W),
      IsOpen W ∧ z∈W ∧ IsOpen (actualSliceOrbitImage (G := G) s W) ∧
      (letI := actualFiniteSliceDeckAction H W hInv
       IsQuotientCoveringMap (actualSliceOrbitProjection (G := G) s W) H) := by
  obtain ⟨W,hW,hWz,hInv,hC₁,hFib⟩ :=
    exists_actual_finite_slice_orbit_fibres H s hs z hStab hFix hEquiv C hCenter hC
  have hO : IsOpen (actualSliceOrbitImage (G := G) s W) :=
    actual_slice_orbit_product_open_image s C hC W hC₁ _ (isOpen_univ.prod hW) (Subset.rfl)
  refine ⟨W,hInv,hW,hWz,hO,?_⟩
  let Q := actualSliceOrbitProjection (G := G) s W
  let j : G×W→G×X := Prod.map id Subtype.val
  have hJ : IsOpenMap j := IsOpenMap.id.prodMap hW.isOpenMap_subtype_val
  have hQcon : Continuous Q :=
    (continuous_fst.smul (hs.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hQopen : IsOpenMap Q := by
    intro U hU
    have hUj : j '' U⊆univ×ˢW := by
      rintro _ ⟨⟨g,x⟩,_,rfl⟩
      exact ⟨mem_univ _,x.2⟩
    have hOU : IsOpen ((Subtype.val : actualSliceOrbitImage (G := G) s W→M) '' (Q '' U)) := by
      have hEq : (Subtype.val : actualSliceOrbitImage (G := G) s W→M) '' (Q '' U) =
          actualSliceOrbitProduct (G := G) s '' (j '' U) := by
        ext y
        constructor
        · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
          exact ⟨j x,⟨x,hx,rfl⟩,rfl⟩
        · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
          exact ⟨Q x,⟨x,hx,rfl⟩,rfl⟩
      rw [hEq]
      exact actual_slice_orbit_product_open_image s C hC W hC₁ _ (hJ _ hU) hUj
    have h := hOU.preimage (continuous_subtype_val : Continuous (Subtype.val : actualSliceOrbitImage (G := G) s W→M))
    simpa only [preimage_image_eq _ Subtype.val_injective] using h
  have hQ : IsQuotientMap Q := hQopen.isQuotientMap hQcon (actualSliceOrbitProjection_surjective s W)
  letI : LocallyCompactSpace W := hW.locallyCompactSpace
  letI aW := actualRestrictedSliceAction H W hInv
  letI : SMul H W := aW.toSMul
  letI : ContinuousConstSMul H W := actualRestrictedSliceAction_continuous H W hInv
  letI aD := actualFiniteSliceDeckAction H W hInv
  letI : SMul H (G×W) := aD.toSMul
  letI : ContinuousConstSMul H (G×W) := actualDiagonalSliceAction_continuousConstSMul (S:=W) H
  letI : IsCancelSMul H (G×W) := actualDiagonalSliceAction_isCancelSMul (S:=W) H
  have hQE : ∀ {x y : G×W},Q x=Q y ↔ x∈MulAction.orbit H y := by
    rintro ⟨g,x⟩ ⟨k,y⟩
    rw [Subtype.ext_iff,show (Q (g,x)).val=actualSliceOrbitProduct (G := G) s (g,x.val) from rfl,
      show (Q (k,y)).val=actualSliceOrbitProduct (G := G) s (k,y.val) from rfl,
      hFib g k x.val y.val x.2 y.2,MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨a,ha,hxy⟩
      refine ⟨a⁻¹,Prod.ext ?_ (Subtype.ext ?_)⟩
      · change k*((a⁻¹)⁻¹:H).val=g
        rw [inv_inv,ha]
      · change a⁻¹ • y.val=x.val
        rw [hxy,inv_smul_smul]
    · rintro ⟨a,ha⟩
      refine ⟨a⁻¹,(congrArg Prod.fst ha).symm,?_⟩
      have he := congrArg (fun p : G×W => p.2.val) ha
      change a • y.val=x.val at he
      exact (inv_smul_smul a y.val).symm.trans (congrArg (fun u : X => a⁻¹•u) he)
  exact hQ.isQuotientCoveringMap_of_properlyDiscontinuousSMul hQE
end OrbitCover

#print axioms actualSliceOrbitProjection
#print axioms actualSliceOrbitProjection_surjective
#print axioms actualSliceOrbitImage_invariant
#print axioms actualRestrictedSliceAction_continuous
#print axioms exists_actual_finite_slice_original_orbit_cover
end CannasHarness.Smooth.Ch30FiniteCoverVolume
