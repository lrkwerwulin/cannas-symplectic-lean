import CannasHarness.Chapter30ActualCompactSliceTransporter
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! From an equivariant transverse slice and a single true local
orbit-product germ, derive global fibers on a smaller invariant
product and openness on its saturation. The neighborhoods are
chosen on the real domain. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
noncomputable section
open Set Function Filter Topology
namespace CannasHarness.Smooth.Ch30FiniteCoverVolume

section ActualOrbitProduct
variable {G X M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M]

def actualSliceOrbitProduct (s : X→M) (p : G×X) : M := p.1 • s p.2

theorem actual_slice_orbit_product_open_image
    (s : X→M) (C : OpenPartialHomeomorph (G×X) M)
    (hC : EqOn (actualSliceOrbitProduct s) C C.source)
    (W : Set X) (hW : ∀ x∈W,((1:G),x)∈C.source)
    (A : Set (G×X)) (hA : IsOpen A) (hAW : A⊆univ×ˢW) :
    IsOpen (actualSliceOrbitProduct s '' A) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨⟨g,x⟩,hgx,rfl⟩
  let L : G×X ≃ₜ G×X := (Homeomorph.mulLeft g).prodCongr (Homeomorph.refl X)
  let T : M ≃ₜ M := Homeomorph.smul g
  let D := C.source ∩ L ⁻¹' A
  have hD : IsOpen D := C.open_source.inter (hA.preimage L.continuous)
  have hDx : ((1:G),x)∈D := by
    refine ⟨hW x (hAW hgx).2,?_⟩
    change (g*1,x)∈A
    simpa only [mul_one] using hgx
  have hIm : IsOpen (T '' (C '' D)) :=
    T.isOpenMap _ (C.isOpen_image_of_subset_source hD inter_subset_left)
  have hImx : actualSliceOrbitProduct s (g,x)∈T '' (C '' D) := by
    refine ⟨C (1,x),mem_image_of_mem C hDx,?_⟩
    change g • C (1,x)=g • s x
    rw [←hC hDx.1]
    change g • ((1:G) • s x)=g • s x
    rw [one_smul]
  apply Filter.mem_of_superset (hIm.mem_nhds hImx)
  rintro q ⟨_,⟨t,ht,rfl⟩,rfl⟩
  refine ⟨L t,ht.2,?_⟩
  change (g*t.1) • s t.2=g • C t
  rw [←hC ht.1]
  exact mul_smul g t.1 (s t.2)

variable [CompactSpace G] [T2Space M]
variable (H : Subgroup G) [Finite H] [MulAction H X] [ContinuousConstSMul H X]

/-- Exact fiber relation for the literal native-action product
formula after shrinking. Only the center germ is input; no
pre-existing orbit-tube uniqueness or covering assumed. -/
theorem exists_actual_finite_slice_orbit_fibres
    (s : X→M) (hs : Continuous s) (z : X)
    (hStab : H=MulAction.stabilizer G (s z))
    (hFix : ∀ a : H,a•z=z)
    (hEquiv : ∀ (a : H) (x : X),s (a•x)=a.val • s x)
    (C : OpenPartialHomeomorph (G×X) M)
    (hCenter : ((1:G),z)∈C.source)
    (hC : EqOn (actualSliceOrbitProduct s) C C.source) :
    ∃ W : Set X, IsOpen W ∧ z∈W ∧
      (∀ (a : H) (x : X),a•x∈W ↔ x∈W) ∧
      (∀ x∈W,((1:G),x)∈C.source) ∧
      ∀ (g k : G) (x y : X), x∈W → y∈W →
        (actualSliceOrbitProduct s (g,x)=actualSliceOrbitProduct s (k,y) ↔
          ∃ a : H,g=k*a.val ∧ y=a•x) := by
  obtain ⟨U,V,hU,hU1,hV,hVz,hUV⟩ :=
    mem_nhds_prod_iff'.mp (C.open_source.mem_nhds hCenter)
  obtain ⟨Z,hZ,hZz,hTrans⟩ :=
    actual_compact_slice_transporter_near_real_stabilizer s hs z H hStab U hU hU1
  let W := actualFiniteSliceCore (H:=H) (V∩Z)
  have hW₀ : W⊆V∩Z := actualFiniteSliceCore_subset _
  have hInv (a : H) (x : X) : a•x∈W ↔ x∈W := actualFiniteSliceCore_invariant _ _ _
  refine ⟨W,actualFiniteSliceCore_isOpen _ (hV.inter hZ),
    actualFiniteSliceCore_fixed_mem _ z ⟨hVz,hZz⟩ hFix,hInv,?_,?_⟩
  · intro x hx
    exact hUV ⟨hU1,(hW₀ hx).1⟩
  · intro g k x y hx hy
    constructor
    · intro h
      let d := k⁻¹*g
      have hD : d • s x=s y := by
        change g • s x=k • s y at h
        exact (mul_smul k⁻¹ g _).trans
          ((congrArg (fun v : M=>k⁻¹•v) h).trans (inv_smul_smul k (s y)))
      obtain ⟨a,ha⟩ := hTrans d x (hW₀ hx).2 y (hW₀ hy).2 hD
      have haW : a•x∈W := (hInv a x).mpr hx
      have hP₁ : (d*(a.val)⁻¹,a•x)∈C.source := hUV ⟨ha,(hW₀ haW).1⟩
      have hP₂ : ((1:G),y)∈C.source := hUV ⟨hU1,(hW₀ hy).1⟩
      have hEq : C (d*(a.val)⁻¹,a•x)=C (1,y) := by
        rw [←hC hP₁,←hC hP₂]
        change (d*(a.val)⁻¹) • s (a•x)=(1:G) • s y
        rw [hEquiv,←mul_smul,inv_mul_cancel_right,one_smul]
        exact hD
      have hSame := C.injOn hP₁ hP₂ hEq
      have hd : d=a.val := mul_inv_eq_one.mp (congrArg Prod.fst hSame)
      exact ⟨a,(mul_inv_cancel_left k g).symm.trans (congrArg (fun x : G=>k*x) hd),
        (congrArg Prod.snd hSame).symm⟩
    · rintro ⟨a,rfl,rfl⟩
      change (k*a.val) • s x=k • s (a•x)
      rw [hEquiv,mul_smul]
end ActualOrbitProduct

#print axioms actualSliceOrbitProduct
#print axioms actual_slice_orbit_product_open_image
#print axioms exists_actual_finite_slice_orbit_fibres
end CannasHarness.Smooth.Ch30FiniteCoverVolume
