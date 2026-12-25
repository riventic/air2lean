//! Calls of the CPython C API, which is deliberately outside the environment boundary
//! (docs/env-boundaries.md §Not claimed): each function is rejected on its own.
const PyObject = opaque {};

extern fn Py_DecRef(object: ?*PyObject) void;
extern fn PyErr_Format(exception: ?*PyObject, format: [*:0]const u8, ...) ?*PyObject;
extern var PyExc_ValueError: ?*PyObject;

/// A function of the C API.
export fn release(object: ?*PyObject) void {
    Py_DecRef(object);
}

/// A variadic function of the C API.
export fn refuse(exception: ?*PyObject, line: c_int) void {
    _ = PyErr_Format(exception, "bad input in line %d", line);
}

/// An object that the interpreter owns.
export fn valueError() ?*PyObject {
    return PyExc_ValueError;
}
