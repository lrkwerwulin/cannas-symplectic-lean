import CannasHarness.HW23ActualStockBorelPullback
import Mathlib.Topology.Connected.LocPathConnected
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-! The degree-zero endpoint comparison for the actual principal Borel
quotient. The base path is pulled back along its true unit interval; the
base itself is not required to be locally path connected. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Function Topology Bundle
open scoped Bundle unitInterval
open scoped CannasHarness.Smooth.HW23ActualStockBorelBundle

namespace CannasHarness.Smooth.HW23ActualBorelEndpointZero

open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualStockBorelBundle
open CannasHarness.Smooth.HW23ActualStockBorelPullback

/-- Local path connectedness needed for the argument is intrinsic to the
unit interval, not an assumption on the Borel base or model fiber. -/
private theorem interval_locPathConnected : LocPathConnectedSpace I := by
  apply locPathConnectedSpace_iff_pathComponentIn_mem_nhds.mpr
  intro t s hs ht
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hs t ht
  have hball : IsPathConnected (Metric.ball t r) := by
    apply IsInducing.subtypeVal.isPathConnected_iff.mpr
    have himg : (Subtype.val : I → ℝ) '' (Metric.ball t r) =
        Set.Icc (0 : ℝ) 1 ∩ Metric.ball (t : ℝ) r := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨y.property,hy⟩
      · rintro ⟨hx,hball⟩
        exact ⟨⟨x,hx⟩,hball,rfl⟩
    rw [himg]
    exact ((convex_Icc (0 : ℝ) 1).inter (convex_ball (t : ℝ) r)).isPathConnected
      ⟨t,t.property,Metric.mem_ball_self hr⟩
  exact Filter.mem_of_superset (Metric.ball_mem_nhds _ hr)
    (hball.subset_pathComponentIn (Metric.mem_ball_self hr) hsub)

section BundlePath
variable {B F : Type*} [TopologicalSpace B] [TopologicalSpace F]
  {A : B → Type*} [∀ b, TopologicalSpace (A b)] [TopologicalSpace (Bundle.TotalSpace F A)]
  [FiberBundle F A] [PathConnectedSpace F]

omit [(b : B) → TopologicalSpace (A b)] [FiberBundle F A] in
private theorem preimage_pathConnected_inside_trivialization
    (T : Trivialization F (π F A)) {s : Set B} (hs : IsPathConnected s)
    (hsub : s ⊆ T.baseSet) : IsPathConnected ((π F A) ⁻¹' s) := by
  letI : PathConnectedSpace s := isPathConnected_iff_pathConnectedSpace.mp hs
  letI : PathConnectedSpace (s × F) := ⟨inferInstance,fun x y =>
    ⟨(PathConnectedSpace.somePath x.1 y.1).prod (PathConnectedSpace.somePath x.2 y.2)⟩⟩
  exact isPathConnected_iff_pathConnectedSpace.mpr
    ((T.preimageHomeomorph hsub).symm.surjective.pathConnectedSpace
      (T.preimageHomeomorph hsub).symm.continuous)

private theorem same_fiber_joined {x y : Bundle.TotalSpace F A} (h : x.proj = y.proj) :
    Joined x y := by
  let T := FiberBundle.trivializationAt F A x.proj
  have hx : x.proj ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt F A x.proj
  have hs := preimage_pathConnected_inside_trivialization T (isPathConnected_singleton x.proj)
    (singleton_subset_iff.mpr hx)
  exact (hs.joinedIn x (mem_singleton _) y (mem_singleton_iff.mpr h.symm)).joined

/-- On an auxiliary locally path-connected base, the saturation of each
total path component is open: in a chart use the open path component of
its base patch and keep the actual connected model fiber. -/
private theorem open_total_pathComponent [LocPathConnectedSpace B] (x : Bundle.TotalSpace F A) :
    IsOpen (pathComponent x) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  let T := FiberBundle.trivializationAt F A y.proj
  let W := pathComponentIn T.baseSet y.proj
  have hyT : y.proj ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt F A y.proj
  have hyW : y.proj ∈ W := mem_pathComponentIn_self hyT
  have hW : IsOpen W := T.open_baseSet.pathComponentIn _
  have hP := preimage_pathConnected_inside_trivialization T
    (isPathConnected_pathComponentIn hyT) (pathComponentIn_subset (F := T.baseSet))
  apply Filter.mem_of_superset ((hW.preimage (FiberBundle.continuous_proj F A)).mem_nhds hyW)
  intro z hz
  exact hy.trans ((hP.joinedIn y hyW z hz).joined)

/-- The clopen reachability argument, applied below only over the actual
unit interval pulled back along a particular base path. -/
private theorem joined_total_over_connected_base [LocPathConnectedSpace B] [ConnectedSpace B]
    (x y : Bundle.TotalSpace F A) : Joined x y := by
  let S := pathComponent x
  have hSo : IsOpen S := open_total_pathComponent x
  have hSco : IsOpen Sᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    apply Filter.mem_of_superset ((open_total_pathComponent z).mem_nhds (mem_pathComponent_self z))
    intro w hw hxw
    exact hz (hxw.trans hw.symm)
  let p := π F A
  have hsat : p ⁻¹' (p '' S) = S := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨w,hw,hwz⟩ := hz
      exact hw.trans (same_fiber_joined hwz)
    · intro z hz
      exact ⟨z,hz,rfl⟩
  have hq : IsQuotientMap p := FiberBundle.isQuotientMap_proj F A
  have hCl : IsClopen (p '' S) := by
    have hCo : IsOpen ((p '' S)ᶜ) := hq.isOpen_preimage.mp (by
      rw [preimage_compl,hsat]
      exact hSco)
    exact ⟨isOpen_compl_iff.mp hCo,(FiberBundle.isOpenMap_proj F A) _ hSo⟩
  have hu := hCl.eq_univ ⟨p x,x,mem_pathComponent_self x,rfl⟩
  change y ∈ S
  rw [← hsat]
  change p y ∈ p '' S
  rw [hu]
  exact mem_univ _

end BundlePath

section Actual

variable (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
  [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousVAdd G P] [ContinuousVAdd G E] [PathConnectedSpace E]
  {ι : Type*} (opens : ι → Set (OrbitSpace G P))
  (charts : ∀ i, PrincipalOpenCoordinates G P (opens i)) (covers : ∀ b, ∃ i, b ∈ opens i)

include opens charts covers in
/-- The actual Borel projection onto its actual orbit space is a quotient
map, with the proof transported along the exact stock reassembly. -/
theorem actualBorelProjection_isQuotientMap :
    IsQuotientMap (borelProjection G P E) := by
  letI := actualBorelFiberBundle G P E opens charts covers
  let J := actualBorelTotalHomeo G P E
  have hfun : borelProjection G P E = (π E (ActualBorelFiber G P E)) ∘ J.symm := by
    funext q
    have h := actualBorelTotalHomeo_over_base G P E (J.symm q)
    change borelProjection G P E (J (J.symm q)) = (J.symm q).proj at h
    rw [J.apply_symm_apply] at h
    exact h
  rw [hfun]
  exact (FiberBundle.isQuotientMap_proj E (ActualBorelFiber G P E)).comp J.symm.isQuotientMap

include opens charts covers in
/-- The actual Borel projection reflects as well as preserves path
connectivity. No local path assumption on the original base or model
fiber is used, and this does not claim a prescribed parametrized lift. -/
theorem actualBorelProjection_joined_iff (q q' : BorelSpace G P E) :
    Joined (borelProjection G P E q) (borelProjection G P E q') ↔ Joined q q' := by
  constructor
  · rintro ⟨γ⟩
    let f : C(I,OrbitSpace G P) := γ.toContinuousMap
    letI : LocPathConnectedSpace I := interval_locPathConnected
    letI : ∀ b : OrbitSpace G P, Zero (ActualBorelFiber G P E b) :=
      actualBorelFiberZeros G P E (Classical.choice (inferInstance : Nonempty E))
    letI := actualStockPulledBorelBundle G P E I f opens charts covers
    let p₀ : StockBorelPullbackTotal G P E I f := ⟨0,⟨q,γ.source.symm⟩⟩
    let p₁ : StockBorelPullbackTotal G P E I f := ⟨1,⟨q',γ.target.symm⟩⟩
    have hp : Joined p₀ p₁ := joined_total_over_connected_base p₀ p₁
    have hcont := (actualBorelTotalHomeo G P E).continuous.comp
      (_root_.Pullback.continuous_lift E (ActualBorelFiber G P E) (f : I → OrbitSpace G P))
    exact ⟨hp.somePath.map hcont⟩
  · rintro ⟨γ⟩
    exact ⟨γ.map (borelProjection_continuous G P E)⟩

#print axioms actualBorelProjection_isQuotientMap
#print axioms actualBorelProjection_joined_iff

/-- The native map on path components is induced by the actual quotient
projection. -/
def actualBorelPathComponentMap :
    ZerothHomotopy (BorelSpace G P E) → ZerothHomotopy (OrbitSpace G P) :=
  ZerothHomotopy.lift (ZerothHomotopy.mk ∘ borelProjection G P E)
    (fun {_ _} γ => ZerothHomotopy.sound (γ.map (borelProjection_continuous G P E)))

include opens charts covers in
theorem actualBorelPathComponentMap_bijective :
    Bijective (actualBorelPathComponentMap G P E) := by
  constructor
  · intro a b h
    obtain ⟨q,rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨q',rfl⟩ := ZerothHomotopy.mk_surjective b
    change ZerothHomotopy.mk (borelProjection G P E q) =
      ZerothHomotopy.mk (borelProjection G P E q') at h
    have hbase : Joined (borelProjection G P E q) (borelProjection G P E q') :=
      Quotient.exact h
    exact Quotient.sound ((actualBorelProjection_joined_iff G P E opens charts covers q q').mp hbase)
  · intro b
    obtain ⟨y,rfl⟩ := ZerothHomotopy.mk_surjective b
    obtain ⟨q,hq⟩ := (actualBorelProjection_isQuotientMap G P E opens charts covers).surjective y
    exact ⟨ZerothHomotopy.mk q,congrArg ZerothHomotopy.mk hq⟩

/-- Not just an equivalence of sets: both genuine path-component
quotient topologies agree. -/
def actualBorelPathComponentHomeo :
    ZerothHomotopy (BorelSpace G P E) ≃ₜ ZerothHomotopy (OrbitSpace G P) where
  toEquiv := Equiv.ofBijective _ (actualBorelPathComponentMap_bijective G P E opens charts covers)
  continuous_toFun :=
    ZerothHomotopy.isQuotientMap_mk.continuous_iff.mpr
      (ZerothHomotopy.isQuotientMap_mk.continuous.comp (borelProjection_continuous G P E))
  continuous_invFun := by
    apply (ZerothHomotopy.isQuotientMap_mk.comp
      (actualBorelProjection_isQuotientMap G P E opens charts covers)).continuous_iff.mpr
    let H := Equiv.ofBijective _ (actualBorelPathComponentMap_bijective G P E opens charts covers)
    exact ZerothHomotopy.isQuotientMap_mk.continuous.congr
      (fun q => (H.symm_apply_apply (ZerothHomotopy.mk q)).symm)

theorem actualBorelPathComponentHomeo_mk (q : BorelSpace G P E) :
    actualBorelPathComponentHomeo G P E opens charts covers (ZerothHomotopy.mk q) =
      ZerothHomotopy.mk (borelProjection G P E q) :=
  rfl

#print axioms actualBorelPathComponentHomeo
#print axioms actualBorelPathComponentHomeo_mk

end Actual

/-- Literal degree-zero endpoint cocycles: a value at every point and
equal values at the endpoints of every continuous path. This models only
the degree-zero cocycle equation, not a new singular cohomology theory. -/
abbrev EndpointZeroCocycle (T K : Type*) [TopologicalSpace T] :=
  {c : T → K // ∀ ⦃a b : T⦄, Path a b → c a = c b}

private def endpointCoefficients (T K : Type*) [TopologicalSpace T] :
    EndpointZeroCocycle T K ≃ (ZerothHomotopy T → K) where
  toFun c := ZerothHomotopy.lift c.1 c.property
  invFun a := ⟨a ∘ ZerothHomotopy.mk,fun {_ _} p => congrArg a (ZerothHomotopy.sound p)⟩
  left_inv _ := Subtype.ext (funext fun _ => rfl)
  right_inv _ := by
    funext q
    obtain ⟨t,rfl⟩ := ZerothHomotopy.mk_surjective q
    rfl

section ActualCocycles

variable (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
  [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousVAdd G P] [ContinuousVAdd G E] [PathConnectedSpace E]
  {ι : Type*} (opens : ι → Set (OrbitSpace G P))
  (charts : ∀ i, PrincipalOpenCoordinates G P (opens i)) (covers : ∀ b, ∃ i, b ∈ opens i)
  (K : Type*)

/-- The comparison of the literal degree-zero endpoint equations is the
actual pullback along the Borel projection, in both directions. -/
def actualBorelEndpointZeroEquiv :
    EndpointZeroCocycle (OrbitSpace G P) K ≃ EndpointZeroCocycle (BorelSpace G P E) K :=
  (endpointCoefficients (OrbitSpace G P) K).trans
    (((actualBorelPathComponentHomeo G P E opens charts covers).toEquiv.symm.arrowCongr
      (Equiv.refl K)).trans (endpointCoefficients (BorelSpace G P E) K).symm)

theorem actualBorelEndpointZeroEquiv_apply (a : EndpointZeroCocycle (OrbitSpace G P) K)
    (q : BorelSpace G P E) :
    (actualBorelEndpointZeroEquiv G P E opens charts covers K a).1 q =
      a.1 (borelProjection G P E q) :=
  rfl

#print axioms actualBorelEndpointZeroEquiv
#print axioms actualBorelEndpointZeroEquiv_apply

end ActualCocycles

end CannasHarness.Smooth.HW23ActualBorelEndpointZero
