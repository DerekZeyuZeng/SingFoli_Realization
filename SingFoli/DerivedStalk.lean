import SingFoli.FlatKernel
import SingFoli.ReductionTower

/-!
# Derived reduction of the smooth stalk

The kernel can be divided by the squared radius. Its j-th power
annihilates the j-th neighborhood ring. The abstract comparison of
resolutions therefore applies simultaneously at all orders.
-/

noncomputable section
namespace SingFoli.SmoothGerm

open Syzygy.Origin SmoothModel Accumulation

/-- The comparison map is the same germ anchor for all j. The predicate
packages the ordinary quotient isomorphisms, the homological vanishing
and the quasi-isomorphisms computed over each quotient ring. -/
theorem derived_reduction {B : System (Fin 8) Space} (hB : FlatRelations B) :
    Stalk.ImageTower (imageMap B) (RingHom.ker ε) :=
  Stalk.image_tower (imageMap B) _ radius radius_mem radius_regular (divide_relation hB)

end SingFoli.SmoothGerm
