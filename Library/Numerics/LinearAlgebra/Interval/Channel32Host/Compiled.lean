module

public import Library.Numerics.LinearAlgebra.Interval.Channel32Host.Program
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.LinearAlgebra.Interval.Channel32Host

verified_compile (exports := [check32, unpack32]) compiled := [check32, unpack32]

end Library.Numerics.LinearAlgebra.Interval.Channel32Host
